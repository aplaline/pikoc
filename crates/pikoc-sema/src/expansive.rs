//! Generic types that would need endlessly many instances: `class A<T> { next: A<A<T>>? }` needs
//! `A<A<int>>` for `A<int>`, `A<A<A<int>>>` for that, and so on. (Every type is laid out per set of
//! type arguments.)
//!
//! Each type parameter is a node, and a field `D<…>` of a type gives edges from the parameters in
//! an argument to `D`'s parameter it's for. An edge grows when the argument is more than the
//! parameter itself: a cycle with one never ends.

use crate::hir::{EnumId, Program, StructId};
use crate::ty::Ty;
use pikoc_diag::{Diagnostic, Span, codes};
use std::collections::{HashMap, HashSet};

type Param = (u32, u32);

pub fn check(p: &Program) -> Vec<Diagnostic> {
    let mut edges: HashMap<Param, Vec<(Param, bool)>> = HashMap::new();
    let mut names: Vec<(u32, &str, Span)> = Vec::new();
    for (i, d) in p.structs.iter().enumerate() {
        if d.generics.is_empty() {
            continue;
        }
        let owner = Ty::type_owner(StructId(i as u32));
        names.push((owner, &d.name, d.name_span));
        for f in &d.fields {
            collect(&f.ty, owner, &mut edges);
        }
        if let Some(b) = d.base {
            link(Ty::type_owner(b), &d.base_args, owner, &mut edges);
        }
    }
    for (i, d) in p.enums.iter().enumerate() {
        if d.generics.is_empty() {
            continue;
        }
        let owner = Ty::enum_owner(EnumId(i as u32));
        names.push((owner, &d.name, d.name_span));
        for f in d.variants.iter().flat_map(|v| &v.fields) {
            collect(&f.ty, owner, &mut edges);
        }
    }
    let reaches = |from: Param, to: Param| {
        let (mut seen, mut todo) = (HashSet::from([from]), vec![from]);
        while let Some(n) = todo.pop() {
            if n == to {
                return true;
            }
            for (m, _) in edges.get(&n).into_iter().flatten() {
                if seen.insert(*m) {
                    todo.push(*m);
                }
            }
        }
        false
    };
    let endless: HashSet<u32> = edges
        .iter()
        .flat_map(|(from, to)| to.iter().map(move |(to, grows)| (*from, *to, *grows)))
        .filter(|(from, to, grows)| *grows && reaches(*to, *from))
        .map(|(from, ..)| from.0)
        .collect();
    names
        .into_iter()
        .filter(|(owner, ..)| endless.contains(owner))
        .map(|(_, name, span)| {
            Diagnostic::error(
                codes::ENDLESS_GENERIC,
                format!("`{name}` would need endlessly many versions of itself"),
            )
            .primary(span, "each one has a field of a bigger one")
            .note("a generic type is compiled once per set of type arguments")
            .help("use the same type arguments in its fields, or `unknown`")
        })
        .collect()
}

/// The edges for every generic type within `t`, a field's type in `owner`.
fn collect(t: &Ty, owner: u32, edges: &mut HashMap<Param, Vec<(Param, bool)>>) {
    match t {
        Ty::Struct(id, _, args) | Ty::Class(id, _, args) | Ty::Iface(id, _, args) => {
            link(Ty::type_owner(*id), args, owner, edges);
        }
        Ty::Enum(id, _, args) => link(Ty::enum_owner(*id), args, owner, edges),
        _ => {}
    }
    each_part(t, &mut |t| collect(t, owner, edges));
}

fn link(to: u32, args: &[Ty], owner: u32, edges: &mut HashMap<Param, Vec<(Param, bool)>>) {
    for (j, a) in args.iter().enumerate() {
        // (`T?` of a `T?` is the same type.)
        let mut bare = a;
        while let Ty::Nullable(t) | Ty::Immutable(t) = bare {
            bare = t;
        }
        let grows = !matches!(bare, Ty::Param(..));
        params(a, owner, &mut |i| {
            edges
                .entry((owner, i))
                .or_default()
                .push(((to, j as u32), grows));
        });
    }
}

fn params(t: &Ty, owner: u32, f: &mut dyn FnMut(u32)) {
    if let Ty::Param(o, i, _) = t
        && *o == owner
    {
        f(*i);
    }
    each_part(t, &mut |t| params(t, owner, f));
}

fn each_part(t: &Ty, f: &mut dyn FnMut(&Ty)) {
    match t {
        Ty::Array(t)
        | Ty::Fixed(t, _)
        | Ty::Nullable(t)
        | Ty::Ref(t)
        | Ty::Lits(t, _)
        | Ty::Distinct(_, _, t)
        | Ty::Immutable(t) => f(t),
        Ty::FixedN(t, n) => {
            f(t);
            f(n);
        }
        Ty::Tuple(ts) => ts.iter().for_each(f),
        Ty::Union(_, ts)
        | Ty::Struct(_, _, ts)
        | Ty::Class(_, _, ts)
        | Ty::Iface(_, _, ts)
        | Ty::Enum(_, _, ts) => ts.iter().for_each(f),
        Ty::Fn(ps, r, ts) => {
            ps.iter().chain(ts.iter()).for_each(&mut *f);
            f(r);
        }
        _ => {}
    }
}

/// Whether `t` is too big to be meant: a generic function that calls itself with a bigger type
/// argument each time gets there.
pub fn too_big(t: &Ty) -> bool {
    fn walk(t: &Ty, depth: u32, parts: &mut u32) -> bool {
        *parts += 1;
        let mut big = depth > 64 || *parts > 4096;
        each_part(t, &mut |t| big = big || walk(t, depth + 1, parts));
        big
    }
    walk(t, 0, &mut 0)
}
