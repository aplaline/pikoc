use std::process::Command;

#[test]
fn version_flag_prints_name_and_version() {
    let out = Command::new(env!("CARGO_BIN_EXE_pikoc"))
        .arg("--version")
        .output()
        .expect("failed to run pikoc");
    assert!(out.status.success());
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert_eq!(
        stdout.trim(),
        format!("pikoc {}", env!("CARGO_PKG_VERSION"))
    );
}

/// `pikoc fmt` (#79) reads the `project.json` of a file named relatively (`pikoc fmt a.pi`), and
/// adds the blank lines the `blankLines` lint rule asks for when it's on.
#[test]
fn fmt_adds_blank_lines_and_reads_the_project_of_a_relative_file() {
    let dir = std::env::temp_dir().join(format!("pikoc-fmt-blank-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("project.json"),
        r#"{"fmt": {"semicolons": true}, "lint": {"blankLines": true}}"#,
    )
    .unwrap();
    std::fs::write(
        dir.join("a.pi"),
        "function f(x: int): int {\n  const y = x+1\n  if (y > 2) {\n    return 1\n  }\n  return y\n}\nfunction g(): void {}\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pikoc"))
        .current_dir(&dir)
        .args(["fmt", "a.pi"])
        .output()
        .expect("run pikoc fmt");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let text = std::fs::read_to_string(dir.join("a.pi")).unwrap();
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(
        text,
        "function f(x: int): int {\n  const y = x + 1;\n\n  if (y > 2) {\n    return 1\n  }\n\n  return y\n}\n\nfunction g(): void {}\n"
    );
}

/// Several `pikoc run`s of one new program at once each build it (into the same cache entry):
/// none runs a half-written executable, or loses its object file to another.
#[test]
fn one_program_runs_several_times_at_once() {
    let dir = std::env::temp_dir().join(format!("pikoc-run-at-once-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("a.pi");
    // (New each time, so that it isn't cached.)
    let text = format!("{:?}", std::time::SystemTime::now()).replace(['{', '}', ' '], "");
    std::fs::write(&file, format!("println(\"{text}\")\n")).unwrap();
    let runs: Vec<_> = (0..6)
        .map(|_| {
            Command::new(env!("CARGO_BIN_EXE_pikoc"))
                .arg("run")
                .arg(&file)
                .stdout(std::process::Stdio::piped())
                .stderr(std::process::Stdio::piped())
                .spawn()
                .expect("run pikoc")
        })
        .collect();
    for r in runs {
        let out = r.wait_with_output().unwrap();
        assert_eq!(
            String::from_utf8_lossy(&out.stdout).trim(),
            text,
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(out.status.success());
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// A build's intermediate files don't replace (and then remove) the user's: `main.o` next to
/// `main.pi` can be their own C object.
#[test]
fn a_build_leaves_other_files_alone() {
    let dir = std::env::temp_dir().join(format!("pikoc-build-beside-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("main.pi"), "println(\"built\")\n").unwrap();
    for f in ["main.o", "app.o", "app.c"] {
        std::fs::write(dir.join(f), "mine").unwrap();
    }
    for out in ["main", "app.v2"] {
        let r = Command::new(env!("CARGO_BIN_EXE_pikoc"))
            .current_dir(&dir)
            .args(["build", "main.pi", "-o", out])
            .output()
            .expect("run pikoc build");
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
    }
    for f in ["main.o", "app.o", "app.c"] {
        assert_eq!(std::fs::read_to_string(dir.join(f)).unwrap(), "mine");
    }
    let left = std::fs::read_dir(&dir).unwrap().flatten();
    let left: Vec<_> = left.map(|e| e.file_name().into_string().unwrap()).collect();
    assert!(!left.iter().any(|n| n.contains(".pikoc.")), "{left:?}");
    std::fs::remove_dir_all(&dir).ok();
}

/// A test file whose program crashes after its tests passed (here in a timer one left) fails.
#[test]
fn a_crash_after_the_tests_fails_the_file() {
    let dir = std::env::temp_dir().join(format!("pikoc-late-crash-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("a.test.pi"),
        "import { test, expect } from \"std/test\"\ntest(\"t\", () => {\n  setTimeout(() => { panic(\"late\") }, 100)\n  expect(1).toBe(1)\n})\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pikoc"))
        .args(["test", "--interp"])
        .arg(&dir)
        .output()
        .expect("run pikoc test");
    std::fs::remove_dir_all(&dir).ok();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(!out.status.success(), "{stdout}");
    assert!(
        stdout.contains("failed after its tests: exit status 101")
            && stdout.contains("files: 0 passed, 1 failed"),
        "{stdout}"
    );
}

/// Arguments and variables that aren't UTF-8 reach a program with U+FFFD for each bad sequence.
#[cfg(unix)]
#[test]
fn arguments_and_variables_that_are_not_utf8() {
    use std::ffi::OsStr;
    use std::os::unix::ffi::OsStrExt;
    let dir = std::env::temp_dir().join(format!("pikoc-not-utf8-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.pi");
    std::fs::write(
        &file,
        "import { args, env } from \"std/process\"\nconst v = env.get(\"BAD\") ?? \"\"\nprintln(`${v} ${v.length} ${args.join(\",\")}`)\n",
    )
    .unwrap();
    let app = dir.join("app");
    let built = Command::new(env!("CARGO_BIN_EXE_pikoc"))
        .arg("build")
        .arg(&file)
        .arg("-o")
        .arg(&app)
        .output()
        .expect("run pikoc build");
    assert!(
        built.status.success(),
        "{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let bad = OsStr::from_bytes(b"a\xffb");
    let native = Command::new(&app).arg(bad).env("BAD", bad).output();
    let native = native.expect("run the program");
    assert_eq!(
        String::from_utf8_lossy(&native.stdout),
        "a\u{fffd}b 3 a\u{fffd}b\n"
    );
    let interp = Command::new(env!("CARGO_BIN_EXE_pikoc"))
        .args(["run", "--interp"])
        .arg(&file)
        .env("BAD", bad)
        .output()
        .expect("run pikoc run");
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(String::from_utf8_lossy(&interp.stdout), "a\u{fffd}b 3 \n");
}

/// Deeply nested source compiles, and what's too deep is an error (both overflowed the stack).
#[test]
fn deeply_nested_source() {
    let dir = std::env::temp_dir().join(format!("pikoc-nesting-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let run = |src: String| {
        std::fs::write(dir.join("a.pi"), src).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_pikoc"))
            .current_dir(&dir)
            .args(["run", "--interp", "a.pi"])
            .output()
            .expect("run pikoc");
        (
            out.status.code(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
        )
    };
    let parens = |n: usize| format!("println({}1{})\n", "(".repeat(n), ")".repeat(n));
    let sum = |n: usize| format!("let a = 1\nprintln({}a)\n", "a + ".repeat(n));
    let ok = [run(parens(1000)), run(sum(2000))];
    let deep = [run(parens(20_000)), run(sum(20_000))];
    std::fs::remove_dir_all(&dir).ok();
    assert_eq!(ok[0], (Some(0), "1\n".into(), String::new()));
    assert_eq!(ok[1], (Some(0), "2001\n".into(), String::new()));
    for (code, _, err) in deep {
        assert_eq!(code, Some(1), "{err}");
        assert_eq!(err.matches("error[").count(), 1, "{err}");
        assert!(err.contains("E0108"), "{err}");
    }
}

/// A program that a signal ends (a crash in C code, say) isn't silent: `pikoc run` says so, and its
/// exit code is a shell's.
#[test]
#[cfg(unix)]
fn run_reports_a_signal() {
    let dir = std::env::temp_dir().join(format!("pikoc-run-signal-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(
        dir.join("a.pi"),
        "extern \"C\" { function abort(): void }\nunsafe { abort() }\n",
    )
    .unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_pikoc"))
        .current_dir(&dir)
        .args(["run", "a.pi"])
        .output()
        .expect("run pikoc run");
    std::fs::remove_dir_all(&dir).ok();
    let err = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(134), "{err}");
    assert!(err.contains("ended by a signal"), "{err}");
}
