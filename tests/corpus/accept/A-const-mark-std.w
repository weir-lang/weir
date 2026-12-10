// corpus.md §5.W.16 A-const-mark-std ✅ R-Comptime: a `const` runs a function of another package that its interface declares `const fn`, std's `is_ascii_alphanumeric` and `is_ascii_digit` here, directly and through the file's own functions; within the file's package nothing needs the mark (R-Comptime clause 8, decision 92)

// std is a package and the file is in none, so `is_ascii_digit` is another package's: std declares it `pub const fn` (its `.iface` header says so), and `A` calls it. `count` and `one` are the file's own, unmarked, as a `const`'s helpers in its package need not be; `B` runs `is_ascii_digit` through them. `twice` is the file's own `const fn`, a root of its package in its turn: what it names of std is marked. Value 1 + 2 + 4 = 7.
//~ OUTCOME value 7
use std::bytes::{is_ascii_alphanumeric, is_ascii_digit};
const A: Int = one(is_ascii_alphanumeric(55u8));
fn one(b: Bool) -> Int { if b { 1 } else { 0 } }
fn count() -> Int { one(is_ascii_digit(48u8)) +% one(is_ascii_digit(57u8)) }
const B: Int = count();
const fn twice(n: Int) -> Int { if is_ascii_digit(49u8) { n +% n } else { 0 } }
const C: Int = twice(B);
fn main() -> Int { A +% B +% C }
//| const A: i64 = one(is_ascii_alphanumeric(b'7'));
//| fn one(b: bool) -> i64 { if b { 1 } else { 0 } }
//| fn count() -> i64 { one(is_ascii_digit(b'0')) +% one(is_ascii_digit(b'9')) }
//| const B: i64 = count();
//| const fn twice(n: i64) -> i64 { if is_ascii_digit(b'1') { n +% n } else { 0 } }
//| const C: i64 = twice(B);
//| fn main() -> i64 { A +% B +% C }
