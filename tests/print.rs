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

#[test]
fn operator_symbols_do_not_run_into_other_tokens() {
    prints_as("A == F( + ) = {F( * ), F( \\cup , 1)}", "A == F( + ) = {F( * ), F( \\cup, 1)}");
    prints_as("A == << > , ( *(4, 6)), M!+(1, 2), G(M!* )>>", "A == << >, ( *(4, 6)), M!+(1, 2), G(M!* )>>");
    prints_as("A == F! !!(4, 6) + F! !!!1", "A == F! !!(4, 6) + F! !!!1");
    prints_as("I == INSTANCE M WITH + <- *, F <- -", "I == INSTANCE M WITH + <- *, F <- -");
}

#[test]
fn implicit_proof_levels() {
    prints_as(
        "THEOREM a\n<*> b PROOF\n<*> c\n<*> QED\n<*>d QED BY c",
        "THEOREM a PROOF <*>. b PROOF <*>. c <*>. QED <*>d. QED BY c",
    );
    prints_as("THEOREM a\n<1> b\n<+> QED\n<1> QED", "THEOREM a PROOF <1>. b <+>. QED <1>. QED");
}

#[test]
fn every_operator_as_a_name() {
    let symbols = "+ - * / ^ = # < > <= >= => <=> ~> -+-> -. .. ... ++ -- ** // ^^ ## $ $$ % %% & && | || ?? !! ' ^+ ^* ^# \
        -| |- |= =| := ::= <: :> . (+) (-) (.) (/) (\\X) /\\ \\/ \\o \\cup \\in \\X \\prec DOMAIN ENABLED SUBSET ~ []  <>";
    let mut parsed = 0;
    for a in symbols.split_whitespace() {
        for b in symbols.split_whitespace() {
            let sources = [
                format!("F( {a} , {b} )"),
                format!("<< {a} >>"),
                format!("<<G( x , {a} ), M! {a} , M! {a} (1, 2)!1, {{ {a} }}, f[ {a} ]>>"),
                format!("( {a} (1, 2)) = {b} (3, 4)"),
                format!("[x |-> {a} , y |-> {b} ]"),
            ];
            for source in sources {
                let Ok(e) = parse_expression(&source) else { continue };
                parsed += 1;
                assert_eq!(parse_expression(&e.to_string()).as_ref(), Ok(&e), "{source} printed as {e}");
            }
        }
    }
    assert!(parsed > 10_000, "{parsed}");
}
