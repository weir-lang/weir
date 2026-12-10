// corpus.md §5.K.77 A-fact-handed-mut-local-place ✅ R-OverflowFact: R-fact-handed-mut-behind-handle lending a field of a local struct, which `b` does not reach: `b.len < 10` survives the call
// `&mut w.len` lends a place of `w`, no region storage, so the call forgets only what may alias `w` (R-OverflowFact clause 9) and `add_proved(b.len, 1u32)` is proved. 3 + 1.
//~ OUTCOME value 4
struct V: forget copy {
    len: u32,
    cap: u32,
}

fn main[al: Alloc]() -> u32 {
    let p = arena[al]();
    let h: Ref[p] V = alloc_ref(p, V { len: 3u32, cap: 10u32 });
    let b = &*h;
    if b.len < 10u32 {
        let w = V { len: 0u32, cap: 0u32 };
        mzs2(&mut w.len, 4294967295u32);
        add_proved(b.len, 1u32)
    } else { 0u32 }
}

fn mzs2(h: &mut u32, x: u32) -> Unit { *h = x }
