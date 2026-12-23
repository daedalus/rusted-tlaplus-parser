//! Maps and sets for keys made of small numbers, such as symbols and source positions.
//!
//! The default hasher of the standard library resists keys chosen to collide, but took a fifth of
//! the time of `--check`. Maps with names from the input as keys keep using it.
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

pub(crate) type Map<K, V> = HashMap<K, V, BuildHasherDefault<NumberHasher>>;
pub(crate) type Set<K> = HashSet<K, BuildHasherDefault<NumberHasher>>;

#[derive(Default, Clone, Copy)]
pub(crate) struct NumberHasher(u64);

impl Hasher for NumberHasher {
    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|b| self.write_u64(u64::from(*b)));
    }

    fn write_u64(&mut self, n: u64) {
        // An odd number with irregular bits, from the golden ratio.
        self.0 = (self.0.rotate_left(5) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }

    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }

    fn write_isize(&mut self, n: isize) {
        self.write_u64(n as u64);
    }

    fn finish(&self) -> u64 {
        // The best mixed bits are the high ones, and the map uses the low ones too.
        self.0.rotate_left(26)
    }
}
