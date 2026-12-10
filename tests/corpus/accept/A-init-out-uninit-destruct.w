// corpus.md §5.K.29 A-init-out-uninit-destruct ✅ R-Init: an `&out` argument initialises an uninitialised local that has drop glue
// Nothing is overwritten (init.rs init_by_call, `was_uninit`), so no W-ExplicitDrop; the local is then destroyed whole and its drop runs.
//~ OUTCOME value 2
struct D: destruct { x: Int } drop { event("d") }
fn put(p: &out D) -> Unit { *p = D { x: 2 }; }
fn main() -> Int {
    let d: D = uninit;
    put(&mut d);
    let v = d.x;
    destroy d;
    v
}
