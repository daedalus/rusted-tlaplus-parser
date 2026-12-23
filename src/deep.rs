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
use std::fmt::{self, Debug, Display, Formatter};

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
    let pretty = f.alternate();
    match Entered::new() {
        Some(_entered) => here(f),
        None => f.write_str(&on_new_stack(|| if pretty { format!("{value:#?}") } else { format!("{value:?}") })),
    }
}
