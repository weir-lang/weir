// corpus.md §5.K.55 R-owner-brand-release-list-entry ❌ W-Type: a branded owner written as a release-list entry
// `Pool[Pool[a;]]` brands a by-value part of a type, which no binder names (W-Type clause 2); `Ty::args` lists no release entries, so `check_ty_wf_in` reads them itself. (kills `src/check/mod.rs:781:13: delete match arm Ty::Owner(_, _, ts) in Checker<'p>::check_ty_wf_in`)
//~ ERROR W-Type @6
fn main[al: Alloc]() -> Int {
    let a = pool[al]();
    let b: Pool[Pool[a;]] = pool[al]();
    destroy b;
    destroy a;
    0
}
