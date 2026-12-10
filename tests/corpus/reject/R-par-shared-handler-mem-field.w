// corpus.md §5.K.53 R-par-shared-handler-mem-field ❌ R-Par: a `shared` handler holding a `Mem` block writes its state, so its token is not portable
// A `Mem` field is a handle into its region (`ref_regions`), so `M` may write its state and its `shared` token is not portable: the `par` branches cannot share `x` (R-ShareCap, R-SharedState). (kills `delete match arm Ty::Mem(r) in Index<'p>::ref_regions_in`)
//~ ERROR R-Par @9
effect E { tail op get() -> Int; }
effect T { tail op tick() -> Unit; }
handler M[fr: Free](m: Mem[_]) for T shared { tail tick() { () } finally { fr.free(self.m) } }
handler C[th: Threads, al: Alloc, fr: Free] for E shared cross {
    tail get() { 0 }
    finally { let m = unsafe { al.alloc(layout_of<Int>()) }; with x = M[fr](m) { par[th] i in 0..2 { x.tick() } } }
}
fn main[th: Threads, al: Alloc, fr: Free]() -> Int { with c = C[th, al, fr] { c.get() } }
