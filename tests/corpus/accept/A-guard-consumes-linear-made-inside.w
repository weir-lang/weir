// corpus.md §5.L.3 A-guard-consumes-linear-made-inside ✅ R-Edge: a guard consumes a linear queue its guarded expression made before the abort
// A-guard-destroys-made-inside with a linear value: the abort path's guard consumes `q`, made inside the guarded block, before the path ends it (R-Edge clause 5; decision 3060).
//~ OUTCOMES value 0 | unwind "m"
fn main[t: Throw]() -> Int {
    let q: Queue[Unit, once] = uninit;
    {
        q = queue();
        if coin() { t.throw("m") } else { () }
    } on_abort {
        drop_empty(q);
    };
    drop_empty(q);
    0
}
