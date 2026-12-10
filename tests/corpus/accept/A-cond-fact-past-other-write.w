// corpus.md §5.K.63 A-cond-fact-past-other-write ✅ R-OverflowFact: `lo < hi && bump(&mut z)` keeps `lo < hi` on its true path though `bump` writes, because it writes only `z`
// Conditions are `Cond` nodes (decision 730): a comparison leaves on two paths, each assuming what it tested where it tested it, and `&&` (`if c { d } else { false }`) takes `d`'s paths from `c`'s true one, so `bump`'s write kills only the facts it can change (its footprint, `z`). Before decision 730 `c`'s atoms were read again from its text after `d` ran, and kept only when `d` wrote nothing at all (decision 689's `inert`). Value 3 + 1.
//~ OUTCOME value 4
fn bump(z: &mut u32) -> Bool { *z = 1u32; true }
fn f(lo: u32, hi: u32) -> u32 {
    let z = 0u32;
    if if lo < hi { bump(&mut z) } else { false } { sub_proved(hi, lo) +% z } else { 0u32 }
}
fn main() -> u32 { f(2u32, 5u32) }
