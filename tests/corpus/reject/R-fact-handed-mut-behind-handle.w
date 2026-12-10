// corpus.md §5.K.77 R-fact-handed-mut-behind-handle ❌ R-OverflowFact, W-Type: an `&mut` argument lending a place behind a `Ref` writes region storage, so every field read through a borrow is forgotten
// `m` is a copy of the handle `h`, so `&mut m.len` lends `h`'s target, which `b` borrows; the call writes `u32::MAX` there, so `b.len < 10` must go and `add_proved(b.len, 1u32)` has no fact. Found by the mutation fuzzer during decision 761 (present at e5cdf577): the place's storage was taken as the handle local `m`, which `b` does not reach. Unchecked, the `fact` monitor fires.
//~ ERROR W-Type @17
//~ ERROR R-OverflowFact @18
//~ UNCHECKED violation fact
struct V: forget copy {
    len: u32,
    cap: u32,
}

fn main[al: Alloc]() -> u32 {
    let p = arena[al]();
    let h: Ref[p] V = alloc_ref(p, V { len: 3u32, cap: 10u32 });
    let b = &*h;
    if b.len < 10u32 {
        let m = h;
        mzs2(&mut m.len, 4294967295u32);
        add_proved(b.len, 1u32)
    } else { 0u32 }
}

fn mzs2(h: &mut u32, x: u32) -> Unit { *h = x }
