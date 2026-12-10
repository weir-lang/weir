// corpus.md §5.K.40 R-expansive-seen-key-cut ❌ W-Type: in a program with an expansive cycle a type walk enters each declaration once, so `W<W<L>>` stops at the inner `W`
// With an expansive use (`grow`, W-Type) a walk's key is the declaration without arguments (`Index::seen_key`), which may stand for any instance: the walk of `p`'s type enters `W` once and meets the inner `W<L>` as that entry (decisions 564, 7276), so it stops there. The program is rejected by W-Type whatever the walk finds; keyed by instance, the walk would reach `L`, R-Linear at `f`.
//~ ERROR W-Type @7
struct L: linear { n: Int }
struct W<T: linear>: forget { a: T }
fn grow<T: copy>(n: Int, x: T) -> Int {
    if n == 0 { 0 } else { grow<Option<T>>(n -% 1, Some<T>(x)) }
}
fn f(p: W<W<L>>) -> Int { 0 }
fn main() -> Int { 0 }
