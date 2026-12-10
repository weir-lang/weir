// corpus.md §5.V R-generic-op-ret-T ❌ R-Escape
// Because an abstract `T` counts as carrying a borrow, `Id<T>.id(x: T) -> T` records `frame` on its result, and a block returning `c.id(&x)` for an inner local `x` is rejected at block end (R-Escape; borrow-liveness monitor).
//~ ERROR R-Escape @9
//~ UNCHECKED violation borrow-liveness
effect Id<T> { tail op id(x: T) -> T; }
handler HId<T: copy> for Id<T> { tail id(x: T) { x } }
fn main() -> Int {
    with c = HId<&Int> {
        let p = { let x = 5; c.id(&x) };
        *p
    }
}
