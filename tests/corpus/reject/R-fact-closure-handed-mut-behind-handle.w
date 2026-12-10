// corpus.md §5.K.77 R-fact-closure-handed-mut-behind-handle ❌ R-OverflowFact, W-Type: R-fact-handed-mut-behind-handle inside a closure called by name, whose body runs at the call
// The mutation fuzzer's minimised mutant (seed 20261761, mutant 219837, `alias-let > store-to-helper@place > borrow-let` on R-fact-borrow-closure-writes): before decision 761 `set`'s write set (region storage) forgot `b.len` at the call, which hid the hole; once its body runs there, the body's `&mut mza1.len` must forget it. Unchecked, the `fact` monitor fires.
//~ ERROR W-Type @17
//~ ERROR R-OverflowFact @21
//~ UNCHECKED violation fact
struct V: forget copy {
    len: u32,
    cap: u32,
}

fn main[al: Alloc]() -> u32 {
    let p = arena[al]();
    let h: Ref[p] V = alloc_ref(p, V { len: 3u32, cap: 10u32 });
    let b = &*h;
    let set = || -> Unit {
        let mza1 = h;
        mzs2(&mut mza1.len, 4294967295u32);
    };
    if b.len < 10u32 {
        set();
        add_proved(b.len, 1u32)
    } else { 0u32 }
}

fn mzs2(h: &mut u32, x: u32) -> Unit { *h = x }
