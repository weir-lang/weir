// corpus.md §5.D.2 R-arc-nonportable-payload ❌ R-Par: an `Arc` of an `Rc` is not portable, so `par` branches may not share it (decision 775)
// `Arc[r] T` is portable exactly when `T` is. Unchecked, the branch reads the inner `Rc` created on thread 0 (migration monitor).
//~ ERROR R-Par @10
//~ UNCHECKED violation migration
effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally {
        let r = arc[al](rc[al](1));
        par[th] i in 0..2 { let v = **r; () };
        destroy r
    }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
