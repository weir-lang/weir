// corpus.md §5.W.5 R-footprint-closure-alias ❌ R-OverflowFact: a closure aliasing a captured `&mut` parameter writes everything behind it
// Found by mutation: `bump`'s closure copies `v` and writes through the copy, which the outer footprint could not follow; a captured writer now makes the footprint everything, so `v.len`'s fact dies at `bump(v)`.
//~ ERROR R-OverflowFact @21
//~ UNCHECKED violation fact
struct V: forget copy {
    len: u32,
    cap: u32,
}

fn bump(v: &mut V) -> Unit {
    let mzf1 = || -> Unit {
        let mza2 = v;
        mza2.len = 4294967295u32;
    };
    mzf1();
}

fn k(v: &mut V) -> u32 {
    if v.len < 10u32 {
        bump(v);
        add_proved(v.len, 1u32)
    } else { 0u32 }
}

fn main() -> u32 {
    let v = V { len: 3u32, cap: 10u32 };
    k(&mut v)
}
