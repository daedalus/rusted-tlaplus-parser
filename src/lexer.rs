//! Lexer for TLA+ (ASCII syntax).
use crate::ast::{Pos, Span};

#[derive(Debug, Clone, PartialEq)]
pub enum Tok {
    Ident(String),
    Number(String),
    Str(String),
    Kw(&'static str),
    Sym(String),
    /// Run of 4+ dashes (module header/separator line).
    Sep,
    /// Run of 4+ equals signs (module end).
    End,
    Error(String),
    Eof,
}

#[derive(Debug, Clone)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
    /// Column that junction-list alignment is judged by. Unlike `span.start.col` it advances to
    /// the next multiple of 8 at a tab, as in SANY.
    pub layout_col: usize,
}

const KEYWORDS: &[&str] = &[
    "MODULE", "EXTENDS", "CONSTANT", "CONSTANTS", "VARIABLE", "VARIABLES", "ASSUME",
    "ASSUMPTION", "AXIOM", "THEOREM", "LEMMA", "PROPOSITION", "COROLLARY", "LOCAL", "INSTANCE",
    "WITH", "LET", "IN", "IF", "THEN", "ELSE", "CASE", "OTHER", "CHOOSE", "SUBSET", "UNION",
    "DOMAIN", "ENABLED", "UNCHANGED", "EXCEPT", "RECURSIVE", "PROOF", "BY", "OBVIOUS", "OMITTED",
    "QED", "DEF", "DEFS", "ONLY", "PROVE", "NEW", "STATE", "ACTION", "TEMPORAL", "LAMBDA",
    "SUFFICES", "HAVE", "TAKE", "WITNESS", "PICK", "USE", "HIDE", "DEFINE",
];

/// Longest match first. All ASCII.
const SYMS: &[&str] = &[
    "-+->", "(\\X)", "<=>", "|->", "::=", "...", ">>_", "(+)", "(-)", "(.)", "(/)", "=>", "->",
    "<-", "<<", ">>", "<>", "[]", "==", ":=", ":>", "<:", "::", "/\\", "..", "!!", "@@", "##", "$$",
    "%%", "&&", "||", "|-", "|=", "-|", "=|", "=<", "<=", ">=", "/=", "//", "++", "--", "-.",
    "**", "^^", "^+", "^*", "^#", "~>", "??", "]_", "(", ")", "{", "}", "[", "]", ",", ";", ":",
    ".", "!", "@", "#", "$", "%", "&", "|", "-", "+", "*", "/", "^", "~", "'", "<", ">", "=",
    "?",
];

/// Everything before the first `---- MODULE` line is ignored (Lamport: text outside
/// the module is a comment). Returns (char index of that line, 1-based line number).
fn find_module_start(src: &str) -> (usize, usize) {
    let mut idx = 0;
    for (n, line) in src.split('\n').enumerate() {
        let t = line.trim_start();
        if t.starts_with("----") && t.trim_start_matches('-').trim_start().starts_with("MODULE") {
            return (idx, n + 1);
        }
        idx += line.chars().count() + 1;
    }
    (0, 1)
}

pub fn tokenize(src: &str, module_mode: bool) -> Vec<Token> {
    tokenize_with(src, module_mode, true)
}

/// `unicode`: accept the Unicode operator synonyms (SANY after 2.19).
pub fn tokenize_with(src: &str, module_mode: bool, unicode: bool) -> Vec<Token> {
    let (i, line) = if module_mode { find_module_start(src) } else { (0, 1) };
    let chars: Vec<char> = src.chars().collect();
    let offset = chars[..i].iter().map(|c| c.len_utf8()).sum();
    Lexer { chars, i, pos: Pos { offset, line, col: 1 }, layout_col: 1, unicode }.run()
}

struct Lexer {
    chars: Vec<char>,
    i: usize,
    /// Position of `chars[i]`.
    pos: Pos,
    layout_col: usize,
    unicode: bool,
}

impl Lexer {
    fn peek(&self) -> Option<char> {
        self.chars.get(self.i).copied()
    }
    fn peek_at(&self, n: usize) -> Option<char> {
        self.chars.get(self.i + n).copied()
    }
    fn bump(&mut self) {
        if let Some(&c) = self.chars.get(self.i) {
            if c == '\n' {
                self.pos.line += 1;
                self.pos.col = 1;
                self.layout_col = 1;
            } else {
                self.pos.col += 1;
                self.layout_col = if c == '\t' { self.layout_col.next_multiple_of(8) } else { self.layout_col } + 1;
            }
            self.pos.offset += c.len_utf8();
            self.i += 1;
        }
    }
    fn bump_n(&mut self, n: usize) {
        for _ in 0..n {
            self.bump();
        }
    }
    fn starts_with(&self, s: &str) -> bool {
        s.chars().enumerate().all(|(k, c)| self.peek_at(k) == Some(c))
    }

    fn skip_trivia(&mut self) -> Result<(), (String, Span)> {
        loop {
            match self.peek() {
                Some(c) if c.is_whitespace() => self.bump(),
                Some('\\') if self.peek_at(1) == Some('*') => {
                    while let Some(c) = self.peek() {
                        if c == '\n' {
                            break;
                        }
                        self.bump();
                    }
                }
                Some('(') if self.peek_at(1) == Some('*') => {
                    let start = self.pos;
                    self.bump_n(2);
                    let open = Span { start, end: self.pos };
                    let mut depth = 1;
                    while depth > 0 {
                        match (self.peek(), self.peek_at(1)) {
                            (None, _) => return Err(("unterminated comment".into(), open)),
                            (Some('('), Some('*')) => {
                                self.bump_n(2);
                                depth += 1;
                            }
                            (Some('*'), Some(')')) => {
                                self.bump_n(2);
                                depth -= 1;
                            }
                            _ => self.bump(),
                        }
                    }
                }
                _ => return Ok(()),
            }
        }
    }

    fn run(mut self) -> Vec<Token> {
        let mut out = Vec::new();
        loop {
            if let Err((msg, span)) = self.skip_trivia() {
                out.push(Token { tok: Tok::Error(msg), span, layout_col: self.layout_col });
                break;
            }
            if self.peek().is_none() {
                break;
            }
            let (start, layout_col) = (self.pos, self.layout_col);
            let tok = self.next_token();
            let end = self.pos;
            // `WF_vars` / `SF_vars` are two tokens: the fairness operator and its subscript.
            match tok {
                Tok::Ident(w) if w.starts_with("WF_") || w.starts_with("SF_") => {
                    let mid = Pos { offset: start.offset + 3, line: start.line, col: start.col + 3 };
                    let kw = if w.starts_with("WF_") { "WF_" } else { "SF_" };
                    out.push(Token { tok: Tok::Kw(kw), span: Span { start, end: mid }, layout_col });
                    if w.len() > 3 {
                        let tok = Tok::Ident(w[3..].to_string());
                        out.push(Token { tok, span: Span { start: mid, end }, layout_col: layout_col + 3 });
                    }
                }
                tok => out.push(Token { tok, span: Span { start, end }, layout_col }),
            }
        }
        out.push(Token { tok: Tok::Eof, span: Span { start: self.pos, end: self.pos }, layout_col: self.layout_col });
        out
    }

    fn next_token(&mut self) -> Tok {
        let c = self.peek().unwrap();

        if c.is_ascii_alphanumeric() || c == '_' {
            let start = self.i;
            while matches!(self.peek(), Some(ch) if ch.is_ascii_alphanumeric() || ch == '_') {
                self.bump();
            }
            let word: String = self.chars[start..self.i].iter().collect();
            return if word.chars().all(|ch| ch.is_ascii_digit()) {
                let mut text = word;
                if self.peek() == Some('.') && matches!(self.peek_at(1), Some(d) if d.is_ascii_digit()) {
                    text.push('.');
                    self.bump();
                    while let Some(d) = self.peek().filter(|d| d.is_ascii_digit()) {
                        text.push(d);
                        self.bump();
                    }
                }
                Tok::Number(text)
            } else if !word.chars().any(|ch| ch.is_ascii_alphabetic()) {
                if word == "_" {
                    Tok::Sym("_".into())
                } else {
                    Tok::Error(format!("invalid identifier `{word}`"))
                }
            } else if let Some(k) = KEYWORDS.iter().find(|k| c.is_ascii_uppercase() && **k == word) {
                Tok::Kw(k)
            } else {
                Tok::Ident(word)
            };
        }

        if c == '"' {
            self.bump();
            let mut s = String::new();
            loop {
                match self.peek() {
                    None | Some('\n') => {
                        return Tok::Error("unterminated string".into());
                    }
                    Some('"') => {
                        self.bump();
                        break;
                    }
                    Some('\\') => {
                        self.bump();
                        let esc = match self.peek() {
                            Some('"') => '"',
                            Some('\\') => '\\',
                            Some('t') => '\t',
                            Some('n') => '\n',
                            Some('f') => '\x0c',
                            Some('r') => '\r',
                            _ => {
                                return Tok::Error("invalid escape in string".into());
                            }
                        };
                        s.push(esc);
                        self.bump();
                    }
                    Some(ch) => {
                        s.push(ch);
                        self.bump();
                    }
                }
            }
            return Tok::Str(s);
        }

        if c == '-' && self.starts_with("----") {
            while self.peek() == Some('-') {
                self.bump();
            }
            return Tok::Sep;
        }
        if c == '=' && self.starts_with("====") {
            while self.peek() == Some('=') {
                self.bump();
            }
            return Tok::End;
        }

        if c == '\\' {
            if let (Some(c1), Some(c2)) = (self.peek_at(1), self.peek_at(2)) {
                let ok = match c1 {
                    'b' | 'B' => matches!(c2, '0' | '1'),
                    'o' | 'O' => ('0'..='7').contains(&c2),
                    'h' | 'H' => c2.is_ascii_hexdigit(),
                    _ => false,
                };
                if ok {
                    let mut text = String::from("\\");
                    text.push(c1);
                    self.bump_n(2);
                    while let Some(d) = self.peek() {
                        let good = match c1 {
                            'b' | 'B' => matches!(d, '0' | '1'),
                            'o' | 'O' => ('0'..='7').contains(&d),
                            _ => d.is_ascii_hexdigit(),
                        };
                        if !good {
                            break;
                        }
                        text.push(d);
                        self.bump();
                    }
                    return Tok::Number(text);
                }
            }
            return match self.peek_at(1) {
                Some(l) if l.is_ascii_alphabetic() => {
                    let mut text = String::from("\\");
                    self.bump();
                    while let Some(ch) = self.peek().filter(|ch| ch.is_ascii_alphabetic()) {
                        text.push(ch);
                        self.bump();
                    }
                    Tok::Sym(match text.as_str() {
                        "\\forall" => "\\A".into(),
                        "\\exists" => "\\E".into(),
                        _ => text,
                    })
                }
                Some('/') => {
                    self.bump_n(2);
                    Tok::Sym("\\/".into())
                }
                _ => {
                    self.bump();
                    Tok::Sym("\\".into())
                }
            };
        }

        for s in SYMS {
            if char::from(s.as_bytes()[0]) == c && self.starts_with(s) {
                self.bump_n(s.len());
                return Tok::Sym((*s).to_string());
            }
        }
        self.bump();
        if let Some(ascii) = self.unicode.then(|| crate::unicode::lookup(c)).flatten() {
            if c == '⟩' && self.peek() == Some('_') {
                self.bump();
                return Tok::Sym(">>_".into());
            }
            return Tok::Sym(ascii.to_string());
        }
        if self.unicode && matches!(c, 'ℕ' | 'ℤ' | 'ℝ') {
            return Tok::Ident(c.to_string()); // an ordinary name; no standard module defines it
        }
        Tok::Error(format!("unexpected character `{c}`"))
    }
}
