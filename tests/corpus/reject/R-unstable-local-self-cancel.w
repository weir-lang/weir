// corpus.md §5.K.28 R-unstable-local-self-cancel ❌ R-OverflowFact
// `x` is borrowed mutably and stays unsettled, so it is no term of the fragment, not even against itself: `sub[p](x, x)` gives `y` no value, and `add_proved(y, 1u32)` is refused although the difference is 0.
//~ ERROR R-OverflowFact @9
fn main[p: Panic]() -> u32 {
    let x = 3u32;
    let r = &mut x;
    *r = 4u32;
    let y = sub[p](x, x);
    add_proved(y, 1u32)
}
