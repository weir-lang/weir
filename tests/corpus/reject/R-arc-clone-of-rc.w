// corpus.md §5.K.90 R-arc-clone-of-rc ❌ W-Type: `arc_clone` of an `Rc` (decision 775)
// (kills `src/check/builtins.rs:148:44: replace match guard matches!(*t, Ty::Rc(c, ..) if c == count) with true in Checker<'p>::check_builtin`) The clone built-in names its count: `arc_clone(&r)` of an `Rc` would make a second handle whose decrements race with the plain ones. Unchecked, this one-thread run is silent: static only.
//~ ERROR W-Type @6
fn main[al: Alloc, fr: Free]() -> Int {
    let r = rc[al](1);
    let b = arc_clone(&r);
    let v = *b;
    destroy b;
    destroy r;
    v
}
