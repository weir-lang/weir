// corpus.md §5.K.18 R-par-share-rc ❌ R-Par

// The branches of `par` share `r: Rc[heap] Int` (migration monitor). (executor mutation pass; kills `check_par`'s `Binding::Local` arm deleted) The branches of `par` share `r: Rc[heap] Int`, which is not portable (R-Par).
//~ ERROR R-Par @9
//~ UNCHECKED violation migration
effect E { tail op get() -> Int; }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally { let r = rc[al](1); par[th] i in 0..2 { let v = *r; () }; destroy r }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
