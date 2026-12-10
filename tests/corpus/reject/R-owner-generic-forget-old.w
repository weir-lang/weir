// corpus.md §5.O.3 R-owner-generic-forget-old ❌ W-Type

// A generic `set<T: forget>` replaces `*p` and forgets the old value; at `T = Arena` the call overwrites the owner `a` while `r` names its region. Forgetting the old arena leaks it, so no monitor observes this one.
//~ ERROR W-Type @13
struct P: forget { x: Int }
fn set<T: forget>(p: &mut T, v: T) -> Unit {
    let o = replace(p, v);
    forget o
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 1 });
    set<Arena>(&mut a, arena[al]());
    r.x
}
