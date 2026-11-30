//! Operator table from "Specifying Systems", ch. 15 / the TLA+ summary.
//! Precedence is a *range* (lo..=hi); two operators whose ranges overlap may
//! not be mixed without parentheses, except a left-associative operator
//! chained with itself.

#[derive(Debug, Clone, Copy)]
pub struct OpInfo {
    pub canon: &'static str,
    pub lo: u8,
    pub hi: u8,
    pub assoc: bool,
}

pub type Row = (&'static [&'static str], u8, u8, bool);

pub static INFIX: &[Row] = &[
    (&["=>"], 1, 1, false),
    (&["<=>", "\\equiv"], 2, 2, false),
    (&["-+->"], 2, 2, false),
    (&["~>"], 2, 2, false),
    (&["/\\", "\\land"], 3, 3, true),
    (&["\\/", "\\lor"], 3, 3, true),
    (
        &[
            "=", "#", "/=", "<", ">", "<=", "=<", "\\leq", ">=", "\\geq", "\\in", "\\notin",
            "\\subset", "\\subseteq", "\\supset", "\\supseteq", "\\prec", "\\preceq", "\\succ",
            "\\succeq", "\\ll", "\\gg", "\\sqsubset", "\\sqsubseteq", "\\sqsupset",
            "\\sqsupseteq", "|-", "|=", "-|", "=|", "\\sim", "\\simeq", "\\approx", "\\cong",
            "\\asymp", "\\doteq", "\\propto", ":=", "::=", "::",
        ],
        5,
        5,
        false,
    ),
    (&["\\cdot"], 5, 14, true),
    (&["@@"], 6, 6, true),
    (&[":>", "<:"], 7, 7, false),
    (&["\\"], 8, 8, false),
    (&["\\cap", "\\intersect"], 8, 8, true),
    (&["\\cup", "\\union"], 8, 8, true),
    (&["..", "..."], 9, 9, false),
    (&["!!"], 9, 13, false),
    (&["##"], 9, 13, true),
    (&["$"], 9, 13, true),
    (&["$$"], 9, 13, true),
    (&["??"], 9, 13, true),
    (&["\\sqcap"], 9, 13, true),
    (&["\\sqcup"], 9, 13, true),
    (&["\\uplus"], 9, 13, true),
    (&["\\wr"], 9, 13, true),
    (&["+"], 10, 10, true),
    (&["++"], 10, 10, true),
    (&["\\oplus", "(+)"], 10, 10, true),
    (&["|"], 10, 11, true),
    (&["||"], 10, 11, true),
    (&["%"], 10, 11, false),
    (&["%%"], 10, 11, true),
    (&["\\X", "\\times"], 10, 13, true),
    (&["-"], 11, 11, true),
    (&["--"], 11, 11, true),
    (&["\\ominus", "(-)"], 11, 11, true),
    (&["*"], 13, 13, true),
    (&["**"], 13, 13, true),
    (&["&"], 13, 13, true),
    (&["&&"], 13, 13, true),
    (&["\\o", "\\circ"], 13, 13, true),
    (&["\\bigcirc"], 13, 13, true),
    (&["\\bullet"], 13, 13, true),
    (&["\\star"], 13, 13, true),
    (&["\\odot", "(.)"], 13, 13, true),
    (&["\\otimes", "(\\X)"], 13, 13, true),
    (&["/"], 13, 13, false),
    (&["//"], 13, 13, false),
    (&["\\div"], 13, 13, false),
    (&["\\oslash", "(/)"], 13, 13, false),
    (&["^", "^^"], 14, 14, false),
];

// Ranges for SUBSET/UNION/DOMAIN and the non-associativity of `!!` follow the behaviour of
// SANY (verified by differential testing), which differs from the printed table.
pub static PREFIX: &[Row] = &[
    (&["~", "\\lnot", "\\neg"], 4, 4, false),
    (&["ENABLED"], 4, 15, false),
    (&["UNCHANGED"], 4, 15, false),
    (&["[]"], 4, 15, false),
    (&["<>"], 4, 15, false),
    (&["SUBSET"], 10, 13, false),
    (&["UNION"], 10, 13, false),
    (&["DOMAIN"], 10, 13, false),
    (&["-"], 12, 12, false),
];

pub static POSTFIX: &[Row] = &[(&["'", "^+", "^*", "^#"], 15, 15, false)];

fn lookup(table: &'static [Row], s: &str) -> Option<OpInfo> {
    table.iter().find(|r| r.0.contains(&s)).map(|r| OpInfo {
        canon: r.0[0],
        lo: r.1,
        hi: r.2,
        assoc: r.3,
    })
}

pub fn infix(s: &str) -> Option<OpInfo> {
    lookup(INFIX, s)
}
pub fn prefix(s: &str) -> Option<OpInfo> {
    lookup(PREFIX, s)
}
pub fn postfix(s: &str) -> Option<OpInfo> {
    lookup(POSTFIX, s)
}
