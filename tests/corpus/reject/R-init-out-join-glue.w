// corpus.md §5.K.31 R-init-out-join-glue ❌ R-Init: an `&out` referent that needs destruction is initialised on one path of a join and not the other
// The `if` leaves `*p` maybe-initialised; the second write then overwrites a live `D` without its drop. A join of storage needing destruction is refused, as it is for a local (R-init-join-destruct-empty); run unchecked, the explicit-drop monitor fires.
//~ ERROR R-Init @7
//~ UNCHECKED violation explicit-drop
struct D: destruct { x: Int } drop { event("d") }
fn put(p: &out D) -> Unit {
    if true { *p = D { x: 2 }; } else { () };
    *p = D { x: 2 };
}
fn main() -> Int {
    let d: D = uninit;
    put(&mut d);
    let v = d.x;
    destroy d;
    v
}
