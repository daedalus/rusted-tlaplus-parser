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
            "\\asymp", "\\doteq", "\\propto", ":=", "::=",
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
    (&["\\wr"], 9, 14, false),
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

// Mirrors tla2sany/parser/Operators.java (values / 10). `!!` and `%` are non-associative there.
pub static PREFIX: &[Row] = &[
    (&["~", "\\lnot", "\\neg"], 4, 4, false),
    (&["ENABLED"], 4, 15, false),
    (&["UNCHANGED"], 4, 15, false),
    (&["[]"], 4, 15, false),
    (&["<>"], 4, 15, false),
    (&["SUBSET"], 8, 8, false),
    (&["UNION"], 8, 8, false),
    (&["DOMAIN"], 9, 9, false),
    (&["-"], 12, 12, false),
];

pub static POSTFIX: &[Row] = &[(&["'", "^+", "^*", "^#"], 15, 15, false)];

fn lookup(table: &'static [Row], s: &str) -> Option<OpInfo> {
    // Rule out the most frequent tokens first. Operators that are words are in capitals.
    let word = |c: char| c.is_ascii_lowercase() || c.is_ascii_digit() || c == '_';
    if s.starts_with(word) || matches!(s, "(" | ")" | "{" | "}" | "[" | "]" | "," | ":" | "==") {
        return None;
    }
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

/// Which SANY behaviour to mirror.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Dialect {
    /// Current SANY (precedence as documented in Lamport's *Summary of TLA+*:
    /// SUBSET/UNION 8-8, DOMAIN 9-9).
    #[default]
    Current,
    /// SANY releases up to at least 2.19 (Aug 2024): SUBSET/UNION/DOMAIN have range 10-13
    /// (fixed upstream in commit 417491e, Nov 2026).
    Sany2024,
}

pub fn prefix_for(d: Dialect, s: &str) -> Option<OpInfo> {
    let mut i = prefix(s)?;
    if d == Dialect::Sany2024 && matches!(s, "SUBSET" | "UNION" | "DOMAIN") {
        i.lo = 10;
        i.hi = 13;
    }
    Some(i)
}

/// The spelling SANY uses for an operator that can be written several ways, e.g. `<=>` and
/// `\equiv`. Two spellings name the same operator exactly when their canonical names are equal.
pub fn canonical(s: &str) -> &str {
    match s {
        "~" | "\\neg" => "\\lnot",
        "/\\" => "\\land",
        "\\/" => "\\lor",
        "<=>" => "\\equiv",
        "#" => "/=",
        "<=" | "=<" => "\\leq",
        ">=" => "\\geq",
        "\\X" => "\\times",
        "\\cap" => "\\intersect",
        "\\cup" => "\\union",
        "\\circ" => "\\o",
        "(+)" => "\\oplus",
        "(-)" => "\\ominus",
        "(.)" => "\\odot",
        "(/)" => "\\oslash",
        "(\\X)" => "\\otimes",
        _ => s,
    }
}
