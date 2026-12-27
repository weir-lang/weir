// corpus.md §5.K R-footprint-write-through-guarded-value ❌ R-OverflowFact × R-Footprint clause 2: `grow` writes `s.m` through a borrow of `*s` that an expression under a guard answers, so the call ends the fact on it
//~ ERROR R-OverflowFact @13
//~ UNCHECKED violation fact
struct S: forget copy { n: u32, m: u32 }
fn grow(s: &mut S) -> Unit {
    let w = { &mut *s } on_abort { () };
    w.m = 4294967295u32;
}
fn main() -> u32 {
    let s = S { n: 1u32, m: 2u32 };
    if s.m < 10u32 {
        grow(&mut s);
        add_proved(s.m, 1u32)
    } else { 0u32 }
}
