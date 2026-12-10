// corpus.md §5.W.5 R-footprint-alias-write ❌ R-OverflowFact: a write through an alias of the parameter is a write of everything
// `grow` writes through `w`, a reborrow of `s`: its footprint is everything, so `s.m`'s fact dies.
//~ ERROR R-OverflowFact @11
//~ UNCHECKED violation fact
struct S: forget copy { n: u32, m: u32 }
fn grow(s: &mut S) -> Unit { let w = &mut *s; w.m = 4294967295u32; }
fn main() -> u32 {
    let s = S { n: 1u32, m: 2u32 };
    if s.m < 10u32 {
        grow(&mut s);
        add_proved(s.m, 1u32)
    } else { 0u32 }
}
