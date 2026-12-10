// corpus.md §5.W.1 R-fact-write-same-borrow ❌ R-OverflowFact: A-fact-write-other-borrow writing the whole referent the fact's borrow reads
// `*p = S { n: 255u8, .. }` writes the storage `p` reaches, so `p.n < 10` is forgotten and `add_proved(p.n, 1u8)` has no fact (decision 835). Unchecked, it overflows and the `fact` monitor fires.
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
struct In: forget copy { x: u8 }
struct S: forget copy { n: u8, i: In }
fn f(p: &mut S) -> u8 {
    if p.n < 10u8 {
        *p = S { n: 255u8, i: In { x: 7u8 } };
        add_proved(p.n, 1u8)
    } else { 0u8 }
}
fn main() -> u8 {
    let s = S { n: 3u8, i: In { x: 0u8 } };
    f(&mut s)
}
