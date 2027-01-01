// corpus.md §5.W.16 A-const-mark-std ✅ R-Comptime: a `const` runs a function of another package that its interface declares `const fn`, std's `Ipv4Addr::from_bits`, `is_loopback` and `is_private` here, directly and through the file's own functions; within the file's package nothing needs the mark (R-Comptime clause 8, decision 92)

// std is a package and the file is in none, so `is_loopback` is another package's: std declares it `pub const fn` (its `.iface` header says so), and `A` calls it. `count` and `one` are the file's own, unmarked, as a `const`'s helpers in its package need not be; `B` runs `is_private` through them. `twice` is the file's own `const fn`, a root of its package in its turn: what it names of std is marked. The addresses are 127.0.0.1, 10.0.0.1 and 192.168.1.1. Value 1 + 2 + 4 = 7.
//~ OUTCOME value 7
use std::ip::{Ipv4Addr::from_bits as from_bits, Ipv4Addr::is_loopback as is_loopback, Ipv4Addr::is_private as is_private};
const A: Int = one(is_loopback(from_bits(2130706433u32)));
fn one(b: Bool) -> Int { if b { 1 } else { 0 } }
fn count() -> Int { one(is_private(from_bits(167772161u32))) +% one(is_private(from_bits(3232235777u32))) }
const B: Int = count();
const fn twice(n: Int) -> Int { if is_loopback(from_bits(2130706433u32)) { n +% n } else { 0 } }
const C: Int = twice(B);
fn main() -> Int { A +% B +% C }
//| const A: i64 = one(Ipv4Addr::from_bits(0x7F00_0001).is_loopback());
//| fn one(b: bool) -> i64 { if b { 1 } else { 0 } }
//| fn count() -> i64 { one(Ipv4Addr::from_bits(0x0A00_0001).is_private()) +% one(Ipv4Addr::from_bits(0xC0A8_0101).is_private()) }
//| const B: i64 = count();
//| const fn twice(n: i64) -> i64 { if Ipv4Addr::from_bits(0x7F00_0001).is_loopback() { n +% n } else { 0 } }
//| const C: i64 = twice(B);
//| fn main() -> i64 { A +% B +% C }
