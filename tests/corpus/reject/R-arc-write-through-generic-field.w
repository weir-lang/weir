// corpus.md §5.K.90 R-arc-write-through-generic-field ❌ W-Type: a write through an `Arc` reached as a generic struct's field, whose type is substituted (decision 775)
// (kills `src/check/places.rs:107:13: delete match arm Cow::Owned(Ty::Rc(Count::Atomic, _, u)) in PurePlace<'c>::deref`) `g.a`'s type is `T` instantiated at `Arc[_] S`, an owned type the place walk computes, so the freeze is checked on it as on a declared one. Unchecked, this one-thread run is silent: static only.
//~ ERROR W-Type @8
struct S: forget { v: Int }
struct G<T>: destruct { a: T }
fn main[al: Alloc, fr: Free]() -> Int {
    let g = G<Arc[_] S> { a: arc[al](S { v: 1 }) };
    (*g.a).v = 2;
    let x = (*g.a).v;
    destroy g;
    x
}
