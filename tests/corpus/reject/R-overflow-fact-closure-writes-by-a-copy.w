// corpus.md §5.W.3 R-overflow-fact-closure-writes-by-a-copy ❌ R-OverflowFact: a closure writes `p.b` by a local of its own that is a copy of `p`
//~ ERROR R-OverflowFact @7
//~ UNCHECKED violation fact
struct S: forget { a: u8, b: u8 }
fn g(p: &mut S) -> u8 {
    let f = || -> Unit { let z = p; z.b = 255u8; };
    if p.b < 10u8 { f(); add_proved(p.b, 1u8) } else { 0u8 }
}
fn main() -> u8 { let s = S { a: 0u8, b: 3u8 }; g(&mut s) }
