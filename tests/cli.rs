//! The command-line tool.
use rusted_tlaplus_parser::parse_module;
use std::io::Write;
use std::process::{Command, Stdio};

fn run(option: &str, source: &str) -> String {
    let mut child = Command::new(env!("CARGO_BIN_EXE_rusted-tlaplus-parser"))
        .args([option, "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(source.as_bytes()).unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn ast_indented_and_compact() {
    let source = "---- MODULE M ----\nA == <<1, \"a\\nb\">>\nB(x) == {x}\n====";
    let module = parse_module(source).unwrap();
    assert_eq!(run("--ast", source), format!("{module:#?}\n"));
    let compact = run("--ast-compact", source);
    assert_eq!(compact, format!("{module:?}\n"));
    assert_eq!(compact.lines().count(), 1);
}
