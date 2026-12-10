// corpus.md §5.K.168 R-canon-row-free-region ❌ R-DropRow: a canonical clause destroys its argument, whose `Box[heap]` field the trait row's `Free` must free, and the installation supplies an arena's `free`
// Decision 2701. The declaration compared the argument's drop row with the trait row by effect name, so the row's `Free` covered `free⟨heap⟩` whatever region the installation's capability serves; it is now R-TypeBound clause 7's pool check, with Δ_inst serving no region the declaration names. Unchecked, the clause destroys `G` with only the arena's `Free` in scope and finds none for `heap` (ambient monitor).
//~ ERROR R-DropRow @9
//~ UNCHECKED violation ambient
effect Consume<Self_> { tail op consume(x: Self_) -> Unit row { Free }; }
handler DropIt<T>[fr: Free] for Consume<T> { tail consume(x: T) { destroy x } }
struct V: forget { x: Int }
struct G: destruct { b: Box[heap] V }
canon Consume<G> = DropIt<G>;
fn main[al: Alloc]() -> Int {
    let g = G { b: new[al] V { x: 5 } };
    let a = arena[al]();
    let n = with a {
        with h = canon Consume<G>[a.free] { h.consume(g) };
        1
    };
    destroy a;
    n
}
