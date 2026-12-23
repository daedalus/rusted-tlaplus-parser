//! Printed text parses to the same tree.
use rusted_tlaplus_parser::*;

#[track_caller]
fn prints_as(source: &str, expected: &str) {
    let m = parse_module(&format!("---- MODULE M ----\n{source}\n====")).unwrap();
    let text = m.units[0].to_string();
    assert_eq!(text, expected);
    assert_eq!(parse_module(&m.to_string()).unwrap(), m);
}

#[test]
fn junction_lists_are_aligned_without_parentheses() {
    prints_as(
        "A ==\n  /\\ a\n  /\\ \\/ b\n     \\/ \\A x \\in S:\n          /\\ x\n          /\\ y\n  /\\ c",
        "A == /\\ a\n     /\\ \\/ b\n        \\/ \\A x \\in S : /\\ x\n                        /\\ y\n     /\\ c",
    );
    prints_as("A == (/\\ a\n      /\\ b) = c", "A == (/\\ a\n      /\\ b) = c");
    prints_as("A == {\"é\", /\\ a\n           /\\ b}", "A == {\"é\", /\\ a\n           /\\ b}");
}

#[test]
fn items_do_not_absorb_the_next_bullet() {
    prints_as("A == /\\ a => b\n     /\\ c", "A == /\\ a => b\n     /\\ c");
    prints_as("A == \\/ \\E x \\in S : x\n     \\/ c", "A == \\/ \\E x \\in S : x\n     \\/ c");
}

#[test]
fn operators_after_a_list_stay_outside_it() {
    prints_as("A == /\\ a\n     /\\ b\n  => c", "A == /\\ a\n     /\\ b\n  => c");
    prints_as("A == /\\ a\n     /\\ b\n /\\ c", "A == /\\ a\n     /\\ b\n  /\\ c");
    prints_as("A == \\/ /\\ a\n        /\\ b\n      => c\n     \\/ d", "A == \\/ /\\ a\n        /\\ b\n      => c\n     \\/ d");
    prints_as("A == /\\ a\n  '", "A == /\\ a\n   '");
    for source in ["/\\ a\n/\\ b", " /\\ a\n /\\ b\n=> c", " /\\ a\n /\\ b\n[1]", " /\\ a\n.f", "~ /\\ a\n  /\\ b"] {
        let e = parse_expression(source).unwrap();
        assert_eq!(parse_expression(&e.to_string()).unwrap(), e, "{e}");
    }
}

#[test]
fn escapes_in_strings() {
    prints_as(r#"A == "\n\t\r\f\\\"""#, r#"A == "\n\t\r\f\\\"""#);
}
