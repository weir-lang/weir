// corpus.md §5.K.55 A-handler-generic-owner-field ✅ R-Escape: a pool moved into a generic handler's `T` field takes its region along: the instance does not depend on the moved binder (value 1)
// `Keep<Pool>(a)` moves `a` into `x: T`; the instance's dependencies are the regions its field values hold (`Ty::held_regions`), which leave out an owner's own brand. Decision 685 had read them with `regions`, so the instance depended on `a`, which the move had just ended: R-Escape at the `with` and at `k.get()`.
//~ OUTCOME value 1
effect Get { tail op get() -> Int; }
handler Keep<T: destruct>(x: T) for Get {
    tail get() { 1 }
    finally { let y = self.x; destroy y }
}
fn main[al: Alloc]() -> Int {
    let a = pool[al]();
    with k = Keep<Pool>(a) { k.get() }
}
