// corpus.md §5.W.5 R-footprint-written-field ❌ R-OverflowFact: the field a callee's footprint covers loses its facts
// `grow` writes `s.n`, so `s.n < 10` dies at the call.
//~ ERROR R-OverflowFact @11
//~ UNCHECKED violation fact
struct S: forget copy { n: u32, m: u32 }
fn grow(s: &mut S) -> Unit { s.n = 4294967295u32; }
fn main() -> u32 {
    let s = S { n: 1u32, m: 2u32 };
    if s.n < 10u32 {
        grow(&mut s);
        add_proved(s.n, 1u32)
    } else { 0u32 }
}
