// corpus.md §5.K.77 R-fact-closure-body-writes-field ❌ R-OverflowFact: a closure called by name whose body writes the field a fact names forgets it where the body runs
// A-fact-closure-body-runs-here with `f` writing `p.b = 255u8`: the body's write at `f()` forgets `p.b < 10`, so `add_proved(p.b, 1u8)` has no fact; unchecked, it computes 255 + 1 and the `fact` monitor fires (decision 761).
//~ ERROR R-OverflowFact @10
//~ UNCHECKED violation fact
struct S: forget { a: u8, b: u8 }
fn g(p: &mut S) -> u8 {
    let f = || -> Unit { p.b = 255u8; };
    if p.b < 10u8 {
        f();
        add_proved(p.b, 1u8)
    } else {
        0u8
    }
}
fn main() -> u8 {
    let s = S { a: 0u8, b: 3u8 };
    g(&mut s)
}
