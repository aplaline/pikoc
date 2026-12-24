//! `pikoc fmt` (spec §14.4, decision 265): a formatter that works on the token stream, so it's
//! lossless: comments and the text of every token are kept, only the whitespace between tokens
//! is rewritten.
//!
//! - Indentation follows bracket nesting (`{`, `(`, `[`, template substitutions), one extra
//!   level for continuation lines (a line starting with `.`/`?.` or a binary operator, or
//!   following a line that ends with one or with `=`).
//! - On a line: no space before `,`, `;`, `)`, `]`, none after `(`, `[`, one after `,`; other
//!   runs of spaces become one (spacing before a trailing comment is kept).
//! - At most one blank line in a row, none at the start or before a closing `}`, no trailing
//!   whitespace, `\n` line ends and a final newline.
//! - `'single'` strings become `"double"` (with `quotes: "double"`) when that needs no new
//!   escapes.
//!
//! - One space around binary operators (`a + b`; not `<`/`>`, `>>`, `..`, which tokens can't
//!   tell apart from generics and ranges).
//! - `semicolons`: a `;` ending a statement line in a block of statements goes (or is added),
//!   except on a block's last statement, whose `;` decides what the block evaluates to.
//! - A line longer than `lineWidth` breaks at its outermost bracket (one item per line), and the
//!   result is laid out again.
//!
//! Tokens spanning several lines (multi-line strings and templates, block comments) are kept
//! verbatim. (`pikoc fmt` also adds the blank lines the `blankLines` lint rule asks for, #79.)

use crate::token::{Punct, TokenKind};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quotes {
    Double,
    Single,
}

/// The `fmt` options of `project.json` (spec §14.4).
#[derive(Clone, Copy, Debug)]
pub struct FmtOptions {
    pub indent: usize,
    pub line_width: usize,
    pub quotes: Quotes,
    pub semicolons: bool,
}

impl Default for FmtOptions {
    fn default() -> Self {
        FmtOptions {
            indent: 2,
            line_width: 100,
            quotes: Quotes::Double,
            semicolons: false,
        }
    }
}

/// Formats a source file. A file that doesn't lex is an error (with the first problem).
pub fn format(src: &str, opts: FmtOptions) -> Result<String, String> {
    let mut text = format_once(src, opts)?;
    // Lines longer than `lineWidth` break at a bracket (#79), then the result is laid out
    // again; a few rounds for brackets inside brackets.
    for _ in 0..10 {
        let broken = break_long_lines(&text, opts.line_width);
        if broken == text {
            break;
        }
        text = format_once(&broken, opts)?;
    }
    Ok(text)
}

/// Breaks each line longer than `width` where [`best_break`] says: at a bracket that opens and
/// closes on it (after the opening bracket, after each comma inside it, not one inside `<…>`,
/// and before the closing one) or after its logical operators. Lines without a good place stay
/// as they are.
fn break_long_lines(text: &str, width: usize) -> String {
    if width == 0 {
        return text.to_string();
    }
    let (tokens, diags) = crate::lexer::lex(pikoc_diag::FileId(0), text);
    if diags.iter().any(|d| d.is_error()) {
        return text.to_string();
    }
    let toks: Vec<(TokenKind, usize, usize)> = tokens
        .into_iter()
        .filter(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof))
        .map(|t| (t.kind, t.span.start as usize, t.span.end as usize))
        .collect();
    // Where to put line breaks (byte offsets: a break goes before the text there).
    let mut breaks: Vec<usize> = Vec::new();
    let mut line_start = 0;
    for line in text.split_inclusive('\n') {
        let line_end = line_start + line.len();
        let shown = line.trim_end_matches('\n');
        if shown.chars().count() > width {
            let on: Vec<usize> = (0..toks.len())
                .filter(|&k| toks[k].1 >= line_start && toks[k].2 <= line_end)
                .collect();
            let indent = shown.len() - shown.trim_start_matches(' ').len();
            let line = Line {
                start: line_start + indent,
                end: line_start + shown.len(),
                indent,
                width,
            };
            if let Some(b) = best_break(&toks, &on, line) {
                breaks.extend(b);
            }
        }
        line_start = line_end;
    }
    if breaks.is_empty() {
        return text.to_string();
    }
    breaks.sort_unstable();
    breaks.dedup();
    let mut out = String::with_capacity(text.len() + breaks.len() * 2);
    let mut last = 0;
    for b in breaks {
        out.push_str(text[last..b].trim_end_matches(' '));
        out.push('\n');
        last = b;
    }
    out.push_str(&text[last..]);
    out
}

/// The line breaks for one long line (its tokens `on`), whichever is less deeply nested (the
/// operators when both are as deep):
/// - around the widest bracket pair worth breaking, and after its top-level commas: a `{…}`, or
///   one holding enough ([`long_item`]) that is a list or a call's or index's brackets (not a
///   grouping `(…)` around one item);
/// - after its lowest-precedence logical operators (`??`/`||`, else `&&`; not those in a
///   condition without a block, `if (a || b) x else y`).
///
/// Breaking a short bracket, `frame[0]`, `f(x)` or `of(1, 2)`, helps nothing, so the line stays long. `None`
/// as well when a token on it spans lines or is a template (kept as written).
fn best_break(toks: &[(TokenKind, usize, usize)], on: &[usize], line: Line) -> Option<Vec<usize>> {
    let mut pairs: Vec<(usize, usize, usize)> = Vec::new(); // (depth, open, close) token indices
    // (depth, enclosing bracket or none, operator) token indices
    let mut logical: Vec<(usize, Option<usize>, usize)> = Vec::new();
    let mut bare_conditions: Vec<usize> = Vec::new();
    let mut open: Vec<usize> = Vec::new();
    for (i, &k) in on.iter().enumerate() {
        match toks[k].0 {
            TokenKind::Punct(Punct::LParen | Punct::LBracket | Punct::LBrace) => open.push(k),
            TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::RBrace) => {
                if let Some(o) = open.pop() {
                    // (Not a condition's `(…)`: `for (` can't end a line.)
                    let ctl = o > 0
                        && matches!(toks[o].0, TokenKind::Punct(Punct::LParen))
                        && matches!(
                            toks[o - 1].0,
                            TokenKind::Kw(
                                crate::token::Kw::If
                                    | crate::token::Kw::While
                                    | crate::token::Kw::For
                                    | crate::token::Kw::Match
                                    | crate::token::Kw::Switch
                                    | crate::token::Kw::Catch
                            )
                        );
                    if !ctl {
                        pairs.push((open.len(), o, k));
                    } else if !matches!(
                        on.get(i + 1).map(|&n| &toks[n].0),
                        Some(TokenKind::Punct(Punct::LBrace))
                    ) {
                        // (A condition without a block after it, `if (a || b) x else y`: its
                        // operators stay together.)
                        bare_conditions.push(o);
                    }
                }
            }
            // (Not the line's last token: nothing would follow the break.)
            TokenKind::Punct(Punct::OrOr | Punct::QQ | Punct::AndAnd) if i + 1 < on.len() => {
                logical.push((open.len(), open.last().copied(), k))
            }
            TokenKind::TemplateHead(_)
            | TokenKind::TemplateMiddle { .. }
            | TokenKind::TemplateTail { .. } => return None,
            _ => {}
        }
    }
    logical.retain(|p| !p.1.is_some_and(|o| bare_conditions.contains(&o)));
    // (Empty pairs, `{}`, have nothing to break.)
    pairs.retain(|p| p.2 > p.1 + 1);
    // Brackets worth breaking: lists, braces, and calls or indexes holding one long item.
    let worth: Vec<(usize, usize, usize)> = pairs
        .iter()
        .copied()
        .filter(|&(_, o, c)| {
            matches!(toks[o].0, TokenKind::Punct(Punct::LBrace))
                || (toks[c].1 - toks[o].2 >= long_item(line.width)
                    && (!items(toks, o, c).is_empty() || !grouping(toks, o)))
        })
        .collect();
    let bracket_depth = worth.iter().map(|p| p.0).min();
    // The least nested operators, if they're all in the same bracket (not in two conditions).
    let op_depth = logical.iter().map(|p| p.0).min().filter(|&d| {
        let mut within = logical.iter().filter(|p| p.0 == d).map(|p| p.1);
        let first = within.next();
        within.all(|w| Some(w) == first)
    });
    match (bracket_depth, op_depth) {
        (Some(b), Some(d)) if d <= b => Some(after_operators(toks, &logical, d, line)),
        (None, Some(d)) => Some(after_operators(toks, &logical, d, line)),
        (Some(b), _) => Some(around(toks, widest(toks, &worth, b))),
        (None, None) => None,
    }
}

/// Whether the `(` at `o` only groups an expression, `(a & b) != 0` (not a call's or a
/// declaration's parameters): breaking inside it never reads well.
fn grouping(toks: &[(TokenKind, usize, usize)], o: usize) -> bool {
    use crate::token::Kw;
    if !matches!(toks[o].0, TokenKind::Punct(Punct::LParen)) || o == 0 {
        return o == 0;
    }
    let call = match &toks[o - 1].0 {
        TokenKind::Ident(_)
        | TokenKind::Kw(Kw::Super | Kw::This)
        | TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::Gt | Punct::Shr) => true,
        // A method named by a keyword: `.finally(…)`, `.catch(…)`.
        TokenKind::Kw(_) => {
            o >= 2 && matches!(toks[o - 2].0, TokenKind::Punct(Punct::Dot | Punct::QDot))
        }
        _ => false,
    };
    !call
}

/// How much (in bytes) a bracket has to hold before it's worth breaking: 30, or a third of a
/// narrower line. Breaking `Vec2.of(10, 0)` gets too little off the line.
fn long_item(width: usize) -> usize {
    (width / 3).min(30)
}

/// The bracket pair at `depth` with the most inside.
fn widest(
    toks: &[(TokenKind, usize, usize)],
    pairs: &[(usize, usize, usize)],
    depth: usize,
) -> (usize, usize) {
    let &(_, o, c) = pairs
        .iter()
        .filter(|p| p.0 == depth)
        .max_by_key(|p| toks[p.2].1 - toks[p.1].2)
        .expect("a pair at the least depth");
    (o, c)
}

/// Breaks after the opening bracket, before each item after the first and before the closing one.
fn around(toks: &[(TokenKind, usize, usize)], (o, c): (usize, usize)) -> Vec<usize> {
    let mut breaks = vec![toks[o].2];
    breaks.extend(items(toks, o, c));
    breaks.push(toks[c].1);
    breaks
}

/// A long line: where its text starts (after the indentation) and ends, its indentation and
/// the width it should fit in.
#[derive(Clone, Copy)]
struct Line {
    start: usize,
    end: usize,
    indent: usize,
    width: usize,
}

/// Breaks after the logical operators at `depth` with the lowest precedence (`??` and `||`, else
/// `&&`), each line ending with an operator so that it continues on the next. Lines are filled:
/// a break goes after the last operator that keeps the line within the width.
fn after_operators(
    toks: &[(TokenKind, usize, usize)],
    logical: &[(usize, Option<usize>, usize)],
    depth: usize,
    line: Line,
) -> Vec<usize> {
    let at: Vec<usize> = logical
        .iter()
        .filter(|p| p.0 == depth)
        .map(|p| p.2)
        .collect();
    let loosest = at
        .iter()
        .any(|&k| matches!(toks[k].0, TokenKind::Punct(Punct::OrOr | Punct::QQ)));
    let places: Vec<usize> = at
        .into_iter()
        .filter(|&k| !loosest || !matches!(toks[k].0, TokenKind::Punct(Punct::AndAnd)))
        .map(|k| toks[k + 1].1)
        .collect();
    let mut breaks = Vec::new();
    let (mut from, mut indent) = (line.start, line.indent);
    for (i, &p) in places.iter().enumerate() {
        // Would the line still fit if it went on to the next place (or the end)?
        let next = places.get(i + 1).copied().unwrap_or(line.end);
        if indent + (next - from) > line.width {
            breaks.push(p);
            from = p;
            // (The layout indents a continuation 2, or 4 inside a bracket.)
            indent = line.indent + if depth == 0 { 2 } else { 4 };
        }
    }
    breaks
}

/// Where the items of the bracket pair `o`…`c` after the first start: after its top-level commas
/// (not one inside `<…>`). Empty for a bracket holding one item.
fn items(toks: &[(TokenKind, usize, usize)], o: usize, c: usize) -> Vec<usize> {
    let mut starts = Vec::new();
    let (mut depth, mut angle) = (0usize, 0usize);
    for k in o + 1..c {
        match &toks[k].0 {
            TokenKind::Punct(Punct::LParen | Punct::LBracket | Punct::LBrace) => depth += 1,
            TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::RBrace) => {
                depth = depth.saturating_sub(1)
            }
            // (A generic's `<…>`: `Map<K, V>` is one item.)
            TokenKind::Punct(Punct::Lt)
                if k > 0 && matches!(toks[k - 1].0, TokenKind::Ident(_)) =>
            {
                angle += 1
            }
            TokenKind::Punct(Punct::Gt) if angle > 0 => angle -= 1,
            TokenKind::Punct(Punct::Shr) if angle > 0 => angle = angle.saturating_sub(2),
            TokenKind::Punct(Punct::Comma) if depth == 0 && angle == 0 => {
                if let Some(next) = toks.get(k + 1)
                    && next.1 < toks[c].1
                {
                    starts.push(next.1);
                }
            }
            _ => {}
        }
    }
    starts
}

fn format_once(src: &str, opts: FmtOptions) -> Result<String, String> {
    let (tokens, diags) = crate::lexer::lex(pikoc_diag::FileId(0), src);
    if let Some(d) = diags.iter().find(|d| d.is_error()) {
        return Err(d.message.clone());
    }
    let toks: Vec<(TokenKind, usize, usize)> = tokens
        .into_iter()
        .filter(|t| !matches!(t.kind, TokenKind::Newline | TokenKind::Eof))
        .map(|t| (t.kind, t.span.start as usize, t.span.end as usize))
        .collect();
    let mut out = String::new();
    // Open brackets, each with the indentation of the line it was opened on.
    let mut stack: Vec<usize> = Vec::new();
    let mut line_indent: usize = 0;
    // The first token of the previous code line (`if`/`else` or not) and its indentation, and
    // this line's.
    let mut prev_line_first: Option<(bool, usize)> = None;
    let mut this_line_first: Option<(bool, usize)> = None;
    let mut prev: Option<usize> = None; // index into toks
    // Whether the token at `prev` is a binary operator (spaced on both sides).
    let mut prev_binary = false;
    // Open `(`s: whether each is a condition's (`if (`); whether `prev` closed one.
    let mut ctl_parens: Vec<(bool, bool)> = Vec::new();
    let mut prev_closed_ctl = false;
    // Whether `prev` closed a `match (…)`/`switch (…)` (its `{` holds arms, not statements).
    let mut closed_match = false;
    // Between `operator` and its parameters (the operator's name).
    let mut in_operator_name = false;
    // The kinds of the open brackets (`{`, `(`, `[`; a template's `${` is `(`), innermost last,
    // and the first token of this line: where semicolons may be added or removed (#79).
    let mut brackets: Vec<(Punct, bool)> = Vec::new();
    let mut line_first_tok: Option<usize> = None;
    // A `class`/`struct`/`enum`/`interface` keyword seen, whose body's `{` hasn't come yet.
    let mut type_header = false;
    let mut line_start = true;
    let mut prev_line_last: Option<usize> = None; // last token of the previous code line
    let mut pos = 0;
    if src.starts_with("#!") {
        // The interpreter line stays the first.
        pos = src.find('\n').unwrap_or(src.len());
        out.push_str(src[..pos].trim_end());
        line_start = false;
    }
    for i in 0..=toks.len() {
        let next_start = toks.get(i).map_or(src.len(), |t| t.1);
        let mut gap = &src[pos..next_start];
        // A template's format spec (`${x:03}`, `${d:yyyy//MM}`): part of the code, kept as it is.
        if gap.trim_start().starts_with(':')
            && toks.get(i).is_some_and(|t| {
                matches!(
                    t.0,
                    TokenKind::TemplateMiddle { .. } | TokenKind::TemplateTail { .. }
                )
            })
        {
            out.push_str(gap);
            line_start = false;
            gap = "";
        }
        // The gap: whitespace and comments.
        let mut newlines = 0usize;
        let mut pieces: Vec<(usize, &str)> = Vec::new(); // (newlines before, comment)
        let mut k = 0;
        let g = gap.as_bytes();
        let mut spaces = 0usize;
        let mut nl_before_piece = 0usize;
        let mut spaces_before_first = 0usize;
        while k < g.len() {
            match g[k] {
                b'\n' => {
                    newlines += 1;
                    nl_before_piece += 1;
                    spaces = 0;
                    k += 1;
                }
                b' ' | b'\t' | b'\r' => {
                    spaces += 1;
                    k += 1;
                }
                b'/' if g.get(k + 1) == Some(&b'/') => {
                    let end = gap[k..].find('\n').map_or(g.len(), |e| k + e);
                    if pieces.is_empty() {
                        spaces_before_first = spaces;
                    }
                    // (Verbatim: trailing spaces in a comment may matter, `// expect: a `.)
                    pieces.push((nl_before_piece, &gap[k..end]));
                    nl_before_piece = 0;
                    k = end;
                }
                b'/' if g.get(k + 1) == Some(&b'*') => {
                    let end = gap[k + 2..].find("*/").map_or(g.len(), |e| k + 2 + e + 2);
                    if pieces.is_empty() {
                        spaces_before_first = spaces;
                    }
                    pieces.push((nl_before_piece, &gap[k..end]));
                    newlines += gap[k..end].matches('\n').count();
                    nl_before_piece = 0;
                    k = end;
                }
                _ => {
                    k += 1;
                }
            }
        }
        let tok = toks.get(i);
        let closer = tok.is_some_and(|t| closes(&t.0));
        // Comments first.
        for (nl, c) in &pieces {
            if out.is_empty() {
                // At the start of the file.
            } else if *nl == 0 && !line_start {
                // A comment after code on the same line: its spacing is kept.
                out.push_str(&" ".repeat(spaces_before_first.max(1)));
            } else {
                if !line_start {
                    out.push('\n');
                }
                if *nl > 1 && !out.is_empty() {
                    out.push('\n');
                }
                line_start = true;
            }
            if line_start {
                let d = stack.last().map_or(0, |l| l + 1);
                out.push_str(&" ".repeat(d * opts.indent));
            }
            if c.starts_with("//") {
                out.push_str(c.trim_end_matches('\r'));
            } else {
                for (n, line) in c.split('\n').enumerate() {
                    if n > 0 {
                        out.push('\n');
                    }
                    out.push_str(line.trim_end());
                }
            }
            line_start = false;
            if c.starts_with("//") {
                // A line comment ends its line.
                out.push('\n');
                line_start = true;
            }
        }
        let Some(&(ref kind, start, end)) = tok else {
            break;
        };
        // `semicolons: false`: a `;` that ends a statement line inside a block goes (#79).
        if !opts.semicolons
            && matches!(kind, TokenKind::Punct(Punct::Semi))
            && newlines == 0
            && pieces.is_empty()
            && semi_ends_statement(&toks, i, src, &brackets)
        {
            pos = end;
            if let Some(next) = toks.get(i + 1)
                && src[end..next.1].contains('\n')
            {
                prev_line_last = prev;
                prev_line_first = this_line_first;
            }
            continue;
        }
        // Line breaks before the token.
        if newlines > 0 && !line_start {
            out.push('\n');
            line_start = true;
        }
        if !out.is_empty() && line_start {
            // A blank line kept (one at most), but not right before a closing bracket.
            // (After comments: the line breaks that followed the last one.)
            let blank = if pieces.is_empty() {
                newlines > 1
            } else {
                nl_before_piece > 1
            };
            if blank && !closer && !out.ends_with("\n\n") && !out.ends_with("{\n") {
                out.push('\n');
            }
        }
        // The last `=` of `===` or `!==`, which are two tokens.
        let triple = matches!(kind, TokenKind::Punct(Punct::Eq))
            && prev.is_some_and(|p| {
                toks[p].2 == start
                    && matches!(toks[p].0, TokenKind::Punct(Punct::EqEq | Punct::NotEq))
            });
        if line_start {
            let mut d = stack.last().map_or(0, |l| l + 1);
            if closer {
                d = stack.last().copied().unwrap_or(0);
            }
            let is_else = matches!(kind, TokenKind::Kw(crate::token::Kw::Else));
            let cont = prev.is_some()
                && !closer
                && !is_else
                && (continues_line(kind)
                    || prev_line_last
                        .is_some_and(|p| ends_line_open(&toks[p].0, &src[toks[p].1..toks[p].2])));
            if cont && !opens_on(&toks, prev_line_last) {
                d += 1;
            }
            // An `else` line of an expression chain: as the `if`/`else` line before it, or one
            // level past a line where the `if` came later (`const v = if (…) a`).
            if is_else && let Some((first_kw, ind)) = prev_line_first {
                d = if first_kw { ind } else { ind + 1 };
            }
            this_line_first = Some((
                matches!(
                    kind,
                    TokenKind::Kw(crate::token::Kw::If | crate::token::Kw::Else)
                ),
                d,
            ));
            out.push_str(&" ".repeat(d * opts.indent));
            line_indent = d;
            line_first_tok = Some(i);
        } else if let Some(p) = prev {
            // Spacing on the line.
            let pk = &toks[p].0;
            let none = gap.is_empty()
                || matches!(
                    kind,
                    TokenKind::Punct(Punct::Comma | Punct::Semi | Punct::RParen | Punct::RBracket)
                )
                || matches!(pk, TokenKind::Punct(Punct::LParen | Punct::LBracket));
            // One space around a binary operator (#79): `a+b` is `a + b`.
            let around_binary = !in_operator_name
                && ((binary_op(kind) && ends_operand(pk, prev_closed_ctl)) || prev_binary);
            if matches!(pk, TokenKind::Punct(Punct::Comma)) || !none || (around_binary && !triple) {
                out.push(' ');
            }
        }
        // (Whether this token is a binary operator: then the next one is spaced from it.)
        let this_binary = !in_operator_name
            && binary_op(kind)
            && (triple || prev.is_some_and(|p| ends_operand(&toks[p].0, prev_closed_ctl)));
        // `operator []=(…)`, `operator +(…)`: an operator's name, as written.
        match kind {
            TokenKind::Kw(crate::token::Kw::Operator) => in_operator_name = true,
            TokenKind::Punct(Punct::LParen) => in_operator_name = false,
            _ => {}
        }
        // `if (…)`, `while (…)`: their `)` ends a condition, not an operand (`if (c) -1`).
        prev_closed_ctl = false;
        // (Whether the token before this one closed a `match (…)`: for a `{` here.)
        let after_match = std::mem::take(&mut closed_match);
        match kind {
            TokenKind::Punct(Punct::LParen) => {
                use crate::token::Kw;
                let before = prev.map(|p| &toks[p].0);
                // (A decorator's `)` doesn't end a statement either; nor does `for await (…)`'s.)
                let for_await = matches!(before, Some(TokenKind::Kw(Kw::Await)))
                    && i >= 2
                    && matches!(toks[i - 2].0, TokenKind::Kw(Kw::For));
                ctl_parens.push((
                    for_await
                        || decorator_args(&toks, i)
                        || matches!(
                            before,
                            Some(TokenKind::Kw(
                                Kw::If | Kw::While | Kw::For | Kw::Match | Kw::Switch | Kw::Catch
                            ))
                        ),
                    matches!(before, Some(TokenKind::Kw(Kw::Match | Kw::Switch))),
                ));
            }
            TokenKind::Punct(Punct::RParen) => {
                let (ctl, m) = ctl_parens.pop().unwrap_or((false, false));
                prev_closed_ctl = ctl;
                closed_match = m;
            }
            _ => {}
        }
        // The token, its text as written (strings may change quotes).
        let text = &src[start..end];
        match kind {
            TokenKind::Str(_) if opts.quotes == Quotes::Double => {
                out.push_str(&double_quoted(text))
            }
            _ => out.push_str(text),
        }
        line_start = false;
        stack_update(&mut stack, kind, &mut line_indent);
        match kind {
            TokenKind::Punct(Punct::LBrace) => {
                // A block of statements, or a body of another kind (#79).
                let stmts = !std::mem::take(&mut type_header)
                    && !after_match
                    && prev.is_none_or(|p| !opens_literal(&toks[p].0));
                brackets.push((Punct::LBrace, stmts));
            }
            TokenKind::Punct(p @ (Punct::LParen | Punct::LBracket)) => brackets.push((*p, false)),
            TokenKind::TemplateHead(_) => brackets.push((Punct::LParen, false)),
            k if closes(k) => {
                brackets.pop();
            }
            TokenKind::Kw(
                crate::token::Kw::Class
                | crate::token::Kw::Struct
                | crate::token::Kw::Enum
                | crate::token::Kw::Interface,
            ) => type_header = true,
            _ => {}
        }
        // `semicolons: true`: a statement line inside a block ends with `;` (#79).
        if opts.semicolons
            && semi_wanted_after(&toks, i, src, &brackets, line_first_tok, prev_closed_ctl)
        {
            out.push(';');
        }
        if let Some(next) = toks.get(i + 1)
            && src[end..next.1].contains('\n')
        {
            prev_line_last = Some(i);
            prev_line_first = this_line_first;
        }
        prev = Some(i);
        prev_binary = this_binary;
        pos = end;
    }
    // Exactly one final newline. (Nothing was put at the end of a line that would need trimming,
    // and what a literal or a comment has there is its own.)
    let mut text = out.trim_start_matches('\n').to_string();
    text.truncate(text.trim_end_matches('\n').len());
    text.push('\n');
    Ok(text)
}

/// Whether the `;` at `toks[i]` ends a statement line that isn't a block's last (#79): it's
/// the last token of its line, directly in a block (or at the top level), and the next line
/// doesn't close the block. (Removing the `;` of a block's last statement would make it the
/// block's value; one inside `(…)` is a `for` header's.)
fn semi_ends_statement(
    toks: &[(TokenKind, usize, usize)],
    i: usize,
    src: &str,
    brackets: &[(Punct, bool)],
) -> bool {
    if !matches!(brackets.last(), None | Some((Punct::LBrace, true))) {
        return false;
    }
    let end = toks[i].2;
    match toks.get(i + 1) {
        // (At the end of the file: a top-level statement, whose value nothing uses.)
        None => brackets.is_empty(),
        Some(next) => {
            src[end..next.1].contains('\n')
                && !matches!(next.0, TokenKind::Punct(Punct::RBrace | Punct::Semi))
                // (`/` would divide what's before it.)
                && !matches!(next.0, TokenKind::Regex { .. })
                && i > 0
                && !matches!(toks[i - 1].0, TokenKind::Punct(Punct::Semi | Punct::LBrace))
        }
    }
}

/// Whether a `;` goes after `toks[i]` (`semicolons: true`, #79): it ends a line that ends an
/// operand (a name, a literal, `)`, `]`), directly in a block (or at the top level), the next
/// line neither closes the block nor continues the expression (`.x`, `+ y`, `else`), and the
/// line isn't a decorator's or a condition's (`if (c)` with its body on the next line).
fn semi_wanted_after(
    toks: &[(TokenKind, usize, usize)],
    i: usize,
    src: &str,
    brackets: &[(Punct, bool)],
    line_first: Option<usize>,
    closed_ctl: bool,
) -> bool {
    use crate::token::Kw;
    if !matches!(brackets.last(), None | Some((Punct::LBrace, true))) {
        return false;
    }
    let k = &toks[i].0;
    if closed_ctl || matches!(k, TokenKind::Punct(Punct::RBrace)) || !ends_operand(k, false) {
        return false;
    }
    if line_first.is_some_and(|f| matches!(toks[f].0, TokenKind::Punct(Punct::At))) {
        return false;
    }
    let Some(next) = toks.get(i + 1) else {
        return brackets.is_empty();
    };
    src[toks[i].2..next.1].contains('\n')
        && !continues_line(&next.0)
        && !crate::newline::continues_at_start(&next.0)
        && !binary_op(&next.0)
        && !matches!(
            next.0,
            TokenKind::Punct(
                Punct::RBrace
                    | Punct::RParen
                    | Punct::RBracket
                    | Punct::LBrace
                    | Punct::Comma
                    | Punct::Semi
                    | Punct::Dot
                    | Punct::QDot
                    | Punct::FatArrow
            ) | TokenKind::Kw(Kw::Else | Kw::Catch | Kw::Finally)
        )
}

/// Whether the `(` at `toks[i]` holds a decorator's arguments (`@a.b(`).
fn decorator_args(toks: &[(TokenKind, usize, usize)], i: usize) -> bool {
    toks[..i]
        .iter()
        .rev()
        .find(|t| !matches!(t.0, TokenKind::Ident(_) | TokenKind::Punct(Punct::Dot)))
        .is_some_and(|t| i > 0 && matches!(t.0, TokenKind::Punct(Punct::At)))
}

/// Whether a `{` after this token starts an object, map or type literal (not statements).
fn opens_literal(k: &TokenKind) -> bool {
    use crate::token::Kw;
    binary_op(k)
        || matches!(
            k,
            TokenKind::Punct(
                Punct::LParen
                    | Punct::LBracket
                    | Punct::Comma
                    | Punct::Colon
                    | Punct::Question
                    | Punct::Lt
                    | Punct::Ellipsis
            ) | TokenKind::Kw(Kw::Return | Kw::Throw | Kw::Yield | Kw::Await)
                | TokenKind::TemplateHead(_)
                | TokenKind::TemplateMiddle { .. }
        )
}

/// Operators spaced on both sides when they're binary (they follow an operand). `<` and `>`
/// aren't: tokens can't tell a comparison from a generic's brackets, so they're kept as
/// written, and so are `>>`/`>>>` (`A<B<C>>` closes two), `..` (ranges) and `*` after a
/// keyword (`import * as`).
fn binary_op(k: &TokenKind) -> bool {
    use Punct::*;
    matches!(
        k,
        TokenKind::Punct(
            EqEq | NotEq
                | LtEq
                | GtEq
                | AndAnd
                | OrOr
                | QQ
                | FatArrow
                | Eq
                | PlusEq
                | MinusEq
                | StarEq
                | SlashEq
                | PercentEq
                | AndEq
                | OrEq
                | CaretEq
                | StarStarEq
                | ShlEq
                | ShrEq
                | UShrEq
                | AndAndEq
                | OrOrEq
                | QQEq
                | Plus
                | Minus
                | Star
                | Slash
                | Percent
                | StarStar
                | Shl
                | And
                | Or
                | Caret
        )
    )
}

/// Whether a token ends an operand, so an operator after it is binary (`a - b`, not `-b`).
/// `closed_ctl`: the token is a `)` closing a condition (`if (c)`), which doesn't.
fn ends_operand(k: &TokenKind, closed_ctl: bool) -> bool {
    use crate::token::Kw;
    if closed_ctl && matches!(k, TokenKind::Punct(Punct::RParen)) {
        return false;
    }
    matches!(
        k,
        TokenKind::Ident(_)
            | TokenKind::Int { .. }
            | TokenKind::BigInt(_)
            | TokenKind::Float { .. }
            | TokenKind::Str(_)
            | TokenKind::Template(_)
            | TokenKind::TemplateTail { .. }
            | TokenKind::Punct(Punct::RParen | Punct::RBracket | Punct::RBrace | Punct::Question)
            | TokenKind::Kw(Kw::This | Kw::True | Kw::False | Kw::Null | Kw::Super)
    )
}

/// Brackets opened on one line all indent their contents one level past that line.
/// `line_indent` is the level brackets opened next on the line take: closing a bracket opened
/// on an earlier line brings it back to that bracket's level (`noBody: bool): T {`).
fn stack_update(stack: &mut Vec<usize>, kind: &TokenKind, line_indent: &mut usize) {
    if opens(kind) {
        // (Several on a line count once: their contents share the next level.)
        stack.push(*line_indent);
    } else if closes(kind)
        && let Some(base) = stack.pop()
        && base < *line_indent
    {
        *line_indent = base;
    }
}

fn opens(k: &TokenKind) -> bool {
    matches!(
        k,
        TokenKind::Punct(Punct::LBrace | Punct::LParen | Punct::LBracket)
            | TokenKind::TemplateHead(_)
    )
}

fn closes(k: &TokenKind) -> bool {
    matches!(
        k,
        TokenKind::Punct(Punct::RBrace | Punct::RParen | Punct::RBracket)
            | TokenKind::TemplateTail { .. }
    )
}

/// A line starting with this token continues the previous one.
fn continues_line(k: &TokenKind) -> bool {
    use Punct::*;
    matches!(
        k,
        TokenKind::Punct(
            Dot | QDot
                | AndAnd
                | OrOr
                | QQ
                | Plus
                | Star
                | Slash
                | Percent
                | EqEq
                | NotEq
                | Or
                | And
                | Caret
                | Question
        )
    )
}

/// A line ending with this token continues on the next one.
fn ends_line_open(k: &TokenKind, _text: &str) -> bool {
    use Punct::*;
    matches!(
        k,
        TokenKind::Punct(
            Eq | AndAnd
                | OrOr
                | QQ
                | Plus
                | Minus
                | Star
                | Slash
                | Percent
                | FatArrow
                | PlusEq
                | MinusEq
        )
    )
}

/// Whether the previous line's last token opened a bracket (its contents are indented by the
/// nesting already).
fn opens_on(toks: &[(TokenKind, usize, usize)], last: Option<usize>) -> bool {
    last.is_some_and(|i| opens(&toks[i].0))
}

/// `'text'` as `"text"` when that needs no new escapes (others as written).
fn double_quoted(text: &str) -> String {
    if text.len() >= 2 && text.starts_with('\'') && !text.starts_with("'''") && text.ends_with('\'')
    {
        let inner = &text[1..text.len() - 1];
        // (One character in single quotes may be a `char`: left alone.)
        let one_char = inner.chars().count() == 1 || (inner.starts_with('\\') && inner.len() <= 6);
        if !one_char && !inner.contains('"') && !inner.contains("\\'") {
            return format!("\"{inner}\"");
        }
    }
    text.to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(s: &str) -> String {
        format(s, FmtOptions::default()).unwrap()
    }

    #[test]
    fn basics() {
        assert_eq!(
            f(
                "function add(a: int,b: int): int {\n    return a+b   \n}\n\n\n\nprintln( add(1 , 2) )"
            ),
            "function add(a: int, b: int): int {\n  return a + b\n}\n\nprintln(add(1, 2))\n"
        );
        assert_eq!(f("const s = 'hi'\n"), "const s = \"hi\"\n");
        assert_eq!(f("const s = 'say \"hi\"'\n"), "const s = 'say \"hi\"'\n");
    }

    #[test]
    fn comments_and_continuations() {
        let src = "// head\nconst x = foo   // trailing\n  .bar()\n  .baz()\n/* block */\nif (x) {\n// inside\nprintln(1)\n}\n";
        assert_eq!(
            f(src),
            "// head\nconst x = foo   // trailing\n  .bar()\n  .baz()\n/* block */\nif (x) {\n  // inside\n  println(1)\n}\n"
        );
    }

    #[test]
    fn format_specs_are_kept() {
        let src = "println(`${d:yyyy//MM} ${d:a/*b}`)\nconst t =\n  `a ${k:03}`\nconst z = 2\n";
        assert_eq!(f(src), src);
        let on = FmtOptions {
            semicolons: true,
            ..FmtOptions::default()
        };
        assert_eq!(
            format("const a = `${k:03}`\nconst b = 1\n", on).unwrap(),
            "const a = `${k:03}`;\nconst b = 1;\n"
        );
    }

    #[test]
    fn semicolons_not_before_a_continuation() {
        let on = FmtOptions {
            semicolons: true,
            ..FmtOptions::default()
        };
        for src in [
            "const ok = a\n  < 2;\n",
            "const n = u\n  as int;\n",
            "const r = 0\n  ..3;\n",
            "function f(): int\n  throws Error {\n  return 1\n}\n",
            "class B\n  extends A {}\n",
            "@derive(\n  Eq\n)\nclass A {}\n",
            "for await (const x of g())\n  println(x);\n",
        ] {
            let once = format(src, on).unwrap();
            assert_eq!(
                once.matches(';').count(),
                src.matches(';').count(),
                "{once}"
            );
        }
    }

    #[test]
    fn semicolon_before_a_regex_stays() {
        let src = "n = 2;\n/b/.test(s)\n";
        assert_eq!(f(src), src);
    }

    #[test]
    fn interpreter_line() {
        for src in [
            "#!/usr/bin/env pikoc\n// comment\nf()\n",
            "#!/usr/bin/env pikoc\n\n// comment\n\nf()\n",
            "#!/usr/bin/env pikoc\nf()\n",
            "#!/usr/bin/env pikoc\n",
        ] {
            assert_eq!(f(src), src);
        }
    }

    #[test]
    fn literals_are_kept_as_they_are() {
        // Spaces at a line's end, and line breaks, are part of a literal that spans lines.
        let src = "const a = `x  \n  y \n`\nconst b = \"\"\"\n  z  \n  \"\"\"\n";
        assert_eq!(f(src), src);
        assert_eq!(
            f("const a = `x\r\ny`  \r\n/* c \r\n d */ \r\nf() // e \r\n\r\n\r\n\r\ng()\r\n"),
            "const a = `x\r\ny`\n/* c\n d */\nf() // e \n\ng()\n"
        );
    }

    #[test]
    fn binary_operators_are_spaced() {
        assert_eq!(f("const x = a+b*-c\n"), "const x = a + b * -c\n");
        // A bigint literal is an operand (#60).
        assert_eq!(f("const n = 12n-3n\n"), "const n = 12n - 3n\n");
        assert_eq!(
            f("x+=1\ny=x??0\nz=(a)-1\n"),
            "x += 1\ny = x ?? 0\nz = (a) - 1\n"
        );
        assert_eq!(f("a===1\na !== -2\n"), "a === 1\na !== -2\n");
        // Unary after a condition, generics, `>>` closing them, operator names: as written.
        assert_eq!(
            f("const v = if (n<0) -1 else 1\n"),
            "const v = if (n<0) -1 else 1\n"
        );
        assert_eq!(
            f("function s<T extends A<T>>(xs: T[]) {}\n"),
            "function s<T extends A<T>>(xs: T[]) {}\n"
        );
        assert_eq!(
            f("class B {\n  operator []=(i: int, v: int): void {}\n}\n"),
            "class B {\n  operator []=(i: int, v: int): void {}\n}\n"
        );
        assert_eq!(f("const f = (x)=>x\n"), "const f = (x) => x\n");
    }

    #[test]
    fn semicolons() {
        let off = FmtOptions::default();
        let on = FmtOptions {
            semicolons: true,
            ..off
        };
        // Removed where a statement line isn't its block's last; a last one is its value.
        let src = "function f(): void {\n  a();\n  b();\n}\nfor (let i = 0; i < 3; i++) {}\n";
        assert_eq!(
            format(src, off).unwrap(),
            "function f(): void {\n  a()\n  b();\n}\nfor (let i = 0; i < 3; i++) {}\n"
        );
        // Added the same way; not in a match, a class, an object, a decorator's line or after
        // a condition whose body is on the next line.
        let src = "const x = 1\nfunction g(): int {\n  log(x)\n  x\n}\nconst k = match (x) {\n  1 => \"a\"\n  _ => \"b\"\n}\nclass C {\n  @dec\n  m(): void {}\n}\nif (x)\n  log(x)\n";
        assert_eq!(
            format(src, on).unwrap(),
            "const x = 1;\nfunction g(): int {\n  log(x);\n  x\n}\nconst k = match (x) {\n  1 => \"a\"\n  _ => \"b\"\n}\nclass C {\n  @dec\n  m(): void {}\n}\nif (x)\nlog(x);\n"
        );
    }

    #[test]
    fn long_lines_break_at_their_outermost_bracket() {
        let opts = FmtOptions {
            line_width: 30,
            ..FmtOptions::default()
        };
        assert_eq!(
            format("const xs = call(alpha, beta, gamma, delta)\n", opts).unwrap(),
            "const xs = call(\n  alpha,\n  beta,\n  gamma,\n  delta\n)\n"
        );
        // Not a condition's parentheses; a generic's commas stay together.
        assert_eq!(
            format("for (const v of [first, second, third]) {}\n", opts).unwrap(),
            "for (const v of [\n  first,\n  second,\n  third\n]) {}\n"
        );
        assert_eq!(
            format("const m = make(Map<string, int>(), other)\n", opts).unwrap(),
            "const m = make(\n  Map<string, int>(),\n  other\n)\n"
        );
        // Stable once broken, and short lines stay.
        let once = format("const xs = call(alpha, beta, gamma, delta)\n", opts).unwrap();
        assert_eq!(format(&once, opts).unwrap(), once);
        assert_eq!(format("f(a, b)\n", opts).unwrap(), "f(a, b)\n");
    }

    #[test]
    fn long_lines_skip_short_brackets() {
        // A short index or argument isn't worth a line of its own: the `||` is.
        let narrow = FmtOptions {
            line_width: 80,
            ..FmtOptions::default()
        };
        let src = "if (frame.length < MavLinkProtocolV1.PAYLOAD_OFFSET || frame[0] != MavLinkProtocolV1.START_BYTE) {\n  fail()\n}\n";
        let out = format(src, narrow).unwrap();
        assert_eq!(
            out,
            "if (frame.length < MavLinkProtocolV1.PAYLOAD_OFFSET ||\n    frame[0] != MavLinkProtocolV1.START_BYTE) {\n  fail()\n}\n"
        );
        assert_eq!(format(&out, narrow).unwrap(), out);
        // Nowhere good to break: the line stays as it is.
        let src = "if ((header.incompatibilityFlags & MavLinkProtocolV2.IFLAG_SIGNED) != 0) new MavLinkPacketSignature(frame) else null\n";
        assert_eq!(format(src, narrow).unwrap(), src);
        // `||` before `&&`, and a list deeper than the operator waits for the next round.
        let opts = FmtOptions {
            line_width: 40,
            ..FmtOptions::default()
        };
        assert_eq!(
            format("const ok = ready && armed || override(a, b)\n", opts).unwrap(),
            "const ok = ready && armed ||\n  override(a, b)\n"
        );
        // Lines are filled: a break only where the next part wouldn't fit.
        assert_eq!(
            format(
                "const bad = a == 1 || b == 2 || c == 3 || d == 4 || e == 5\n",
                opts
            )
            .unwrap(),
            "const bad = a == 1 || b == 2 ||\n  c == 3 || d == 4 || e == 5\n"
        );
        // Operators in two conditions aren't one list: the line stays.
        let src = "const r = if (p == 1 || q == 2) 16 else if (p == 3 || q == 4) 8 else 0\n";
        assert_eq!(format(src, opts).unwrap(), src);
        // An `if` expression's condition stays whole.
        let src = "const prefix = if (!alternate || radix == 10) \"\" else \"0x\"\n";
        assert_eq!(format(src, opts).unwrap(), src);
        // The outermost bracket worth it, not a short list deep inside.
        let src = "expect(hex(new MavLinkProtocolV2(79, 143).serialize(m, 80))).toBe(\"fd090000504f8f000000daa8c4b549f31a60a776b0\")\n";
        assert_eq!(
            f(src),
            "expect(\n  hex(new MavLinkProtocolV2(79, 143).serialize(m, 80))\n).toBe(\"fd090000504f8f000000daa8c4b549f31a60a776b0\")\n"
        );
        // Short lists aren't worth a break either.
        let src = "const m = Mat3.translation(Vec2.of(10, 0)) * Mat3.rotation(Math.PI / 2) * Mat3.scaling(Vec2.of(2, 2))\n";
        assert_eq!(f(src), src);
        // A method named by a keyword is a call: its argument is worth a break.
        let src = "async function f(): Promise<void> {\n  const t = await Promise.reject<string>(new Error(\"nope\")).finally(() => println(\"finally on rejection\"))\n}\n";
        assert_eq!(
            f(src),
            "async function f(): Promise<void> {\n  const t = await Promise.reject<string>(new Error(\"nope\")).finally(\n    () => println(\"finally on rejection\")\n  )\n}\n"
        );
        // A list at the top beats an operator inside it.
        assert_eq!(
            format("const x = call(alpha || beta, gamma, delta)\n", opts).unwrap(),
            "const x = call(\n  alpha || beta,\n  gamma,\n  delta\n)\n"
        );
    }

    #[test]
    fn idempotent() {
        let src = "const t = `a ${\n  x\n} b`\nconst y =\n  1 +\n  2\n";
        let once = f(src);
        assert_eq!(f(&once), once);
    }
}
