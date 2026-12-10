// corpus.md §5.K.33 R-handler-field-concrete-region ❌ W-Type: a handler field `b: Box[heap] N` takes a box in `heap`; `heap` is no slot an argument fixes
// (kills `src/check/handlers.rs:572:79: replace && with || in Checker<'p>::check_with`) Only `_` and the handler's own type parameters are slots a constructor argument fixes (R-Home); `heap` is not one, so an arena box for `b: Box[heap] N` is W-Type rather than renaming `heap` to `c`.
//~ ERROR W-Type @12
struct N: forget { x: Int }
effect E { tail op get() -> Int; }
handler H<T: copy>[fr: Free[heap]](b: Box[heap] N, d: T) for E {
    tail get() { self.b.x }
    finally { let b = self.b; destroy b }
}
fn main[al: Alloc, fr: Free]() -> Int {
    let c = arena[al]();
    with h = H<Int>[fr](with c { new[c.alloc] N { x: 1 } }, 0) { h.get() }
}
//~ UNCHECKED violation region-identity
