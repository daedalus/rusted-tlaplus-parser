//! Recursion over deeply nested input without overflowing the stack.
//!
//! The parser and the passes over the AST are recursive, and the caller may run them on a small
//! stack (2 MiB in threads by default). They call themselves through [`deeper`], which continues on
//! a new thread with its own stack when a number of nested calls has been made on the current one.
//! Ordinary input never nests that far.
//!
//! Dropping a tree is recursive too and cannot be redirected like this, but takes less than 500
//! bytes a level: [`MAX_NESTING`] keeps it within 2 MiB.
use std::cell::Cell;
use std::fmt::{self, Debug, Display, Formatter, Write};

/// The parser rejects input nested deeper than this. With the default Java settings SANY overflows
/// its stack before that.
pub const MAX_NESTING: usize = 3000;

/// Calls made on the stack of the caller. In debug builds each takes up to 25 KiB.
const FIRST: usize = 32;
/// Calls made on each new stack, and its size, of which only the part in use takes up memory.
const NEXT: usize = 1000;
const STACK: usize = 48 << 20;

thread_local! {
    /// Nested calls that can still be made on this stack.
    static LEFT: Cell<usize> = const { Cell::new(FIRST) };
}

/// Counts one nested call until dropped, also when unwinding.
struct Entered;

impl Entered {
    /// `None` if the current stack is used up.
    fn new() -> Option<Entered> {
        LEFT.with(|left| {
            left.set(left.get().checked_sub(1)?);
            Some(Entered)
        })
    }
}

impl Drop for Entered {
    fn drop(&mut self) {
        LEFT.with(|left| left.set(left.get() + 1));
    }
}

fn on_new_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    let mut f = Some(f);
    let done = std::thread::scope(|scope| {
        let run = || {
            LEFT.with(|left| left.set(NEXT));
            f.take().unwrap()()
        };
        let thread = std::thread::Builder::new().stack_size(STACK).spawn_scoped(scope, run).ok()?;
        Some(thread.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
    });
    // Without threads, as on some WebAssembly targets, go on with the stack there is.
    done.unwrap_or_else(|| f.take().unwrap()())
}

/// Calls `f`, which may recurse, with enough stack.
pub(crate) fn deeper<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    match Entered::new() {
        Some(_entered) => f(),
        None => on_new_stack(f),
    }
}

/// Prints `value` with `here`, its implementation of `Display`, with enough stack. A `Formatter`
/// cannot be used from another thread, so a new stack starts with a string of its own.
pub(crate) fn display<T: Display + Sync>(
    value: &T, f: &mut Formatter, here: impl FnOnce(&mut Formatter) -> fmt::Result,
) -> fmt::Result {
    match Entered::new() {
        Some(_entered) => here(f),
        None => f.write_str(&on_new_stack(|| value.to_string())),
    }
}

/// The same for `Debug`.
pub(crate) fn debug<T: Debug + Sync>(
    value: &T, f: &mut Formatter, here: impl FnOnce(&mut Formatter) -> fmt::Result,
) -> fmt::Result {
    if f.alternate() {
        return write!(Indented { out: f, depth: 0, quoted: false, escaped: false, gap: Gap::None }, "{value:?}");
    }
    match Entered::new() {
        Some(_entered) => here(f),
        None => f.write_str(&on_new_stack(|| format!("{value:?}"))),
    }
}

/// Turns the output of `{:?}` into that of `{:#?}`. The standard library sends each character
/// through one adapter per level of nesting, which takes minutes for deep trees.
///
/// This relies on the values in the AST: outside of string literals, brackets and commas only
/// occur as punctuation of structs, tuples and lists.
struct Indented<'a, 'b> {
    out: &'a mut Formatter<'b>,
    depth: usize,
    /// Inside a string literal, and there just after a backslash.
    quoted: bool,
    escaped: bool,
    gap: Gap,
}

/// What to write before the next token.
#[derive(Clone, Copy, PartialEq)]
enum Gap {
    None,
    Space,
    /// After an opening bracket. Nothing if the closing one follows.
    Opened,
    Line,
}

impl Indented<'_, '_> {
    fn new_line(&mut self) -> fmt::Result {
        const SPACES: &str = "                                                                ";
        self.out.write_str("\n")?;
        let mut width = 4 * self.depth;
        while width > 0 {
            let n = width.min(SPACES.len());
            self.out.write_str(&SPACES[..n])?;
            width -= n;
        }
        Ok(())
    }

    fn fill_gap(&mut self) -> fmt::Result {
        match std::mem::replace(&mut self.gap, Gap::None) {
            Gap::None => Ok(()),
            Gap::Space => self.out.write_str(" "),
            Gap::Opened | Gap::Line => self.new_line(),
        }
    }
}

impl Write for Indented<'_, '_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        // Start of the part of `text` that is still to be copied.
        let mut from = 0;
        for (i, c) in text.bytes().enumerate() {
            if self.quoted {
                self.quoted = self.escaped || c != b'"';
                self.escaped = !self.escaped && c == b'\\';
                continue;
            }
            if matches!(c, b' ' | b')' | b']' | b'}') {
                self.out.write_str(&text[from..i])?;
                from = i + 1;
            }
            match c {
                b' ' if self.gap == Gap::None => self.gap = Gap::Space,
                b' ' => {}
                b')' | b']' | b'}' => {
                    self.depth -= 1;
                    if self.gap != Gap::Opened {
                        self.out.write_str(",")?;
                        self.new_line()?;
                    }
                    self.gap = Gap::None;
                    from = i;
                }
                _ => {
                    if self.gap != Gap::None {
                        self.fill_gap()?;
                        from = i;
                    }
                    match c {
                        b'"' => self.quoted = true,
                        b'(' | b'[' | b'{' | b',' => {
                            self.out.write_str(&text[from..=i])?;
                            from = i + 1;
                            self.depth += (c != b',') as usize;
                            self.gap = if c == b',' { Gap::Line } else { Gap::Opened };
                        }
                        _ => {}
                    }
                }
            }
        }
        self.out.write_str(&text[from..])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug)]
    #[allow(dead_code)]
    enum Sample {
        Unit,
        Tuple(&'static str, Vec<Sample>),
        Struct { pair: (usize, Option<Box<Sample>>), text: String },
    }

    struct Fast<'a>(&'a Sample);

    impl Debug for Fast<'_> {
        fn fmt(&self, f: &mut Formatter) -> fmt::Result {
            debug(self.0, f, |_| unreachable!())
        }
    }

    #[test]
    fn indented_output_is_as_in_the_standard_library() {
        let text = "a (b), [\"c\\\" {d }\n\\".to_string();
        let inner = Sample::Struct { pair: (1, Some(Box::new(Sample::Tuple("", vec![])))), text: text.clone() };
        let s = Sample::Tuple("\\", vec![Sample::Unit, inner, Sample::Struct { pair: (2, None), text }]);
        assert_eq!(format!("{:#?}", Fast(&s)), format!("{s:#?}"));
        assert_eq!(format!("{:#?}", [Fast(&s)]), format!("{:#?}", [s]));
    }
}
