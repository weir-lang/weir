// corpus.md §5.K.58 A-closure-cap-unregioned-beside-alloc ✅ R-Home: a closure's capability parameter of an effect that carries no region serves none, so passing it beside an `Alloc[r]` leaves the callee's ambient region to `r`
// Inside the region-polymorphic closure `h`, `both[e, a](1)` fixes `both`'s ambient region `_` from `a: Alloc[r]` alone: `e: E` gets no region in the closure (`check_closure` gives the ambient one only to a parameter whose effect carries `_`), so it fixes no slot. Given `main`'s ambient `heap`, `e` would fix `_` to `heap` first and `a` would be R-Home. `h` is called directly, so the case is inside the native slice. Value 8. (kills `src/check/calls.rs:1222:29: replace match guard sig.region.as_deref() == Some(AMBIENT) with true in Checker<'p>::check_closure`)
//~ OUTCOME value 8
effect E { tail op get() -> Int; }
handler F for E { tail get() { 7 } }
struct B: forget { v: Int }
fn both[e: E, a: Alloc](x: Int) -> Int { let b = new[a] B { v: x }; let v = b.v; destroy[a] b; v +% e.get() }
fn main[al: Alloc]() -> Int {
    with e = F {
        let h = for<r: region>[e: E, a: Alloc[r]] || -> Int { both[e, a](1) };
        let frame = arena[al]();
        with frame { h[e, frame.alloc]() }
    }
}
