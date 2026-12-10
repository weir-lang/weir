// corpus.md §5.K.29 R-init-out-overwrites-destruct ❌ W-ExplicitDrop: an `&out` argument overwrites a value that needs destruction
// `d` holds a value whose drop glue is still owed; the call overwrites it without running that drop (init.rs init_by_call, `must_destroy`).
//~ ERROR W-ExplicitDrop @8
struct D: destruct { x: Int } drop { event("d") }
fn put(p: &out D) -> Unit { *p = D { x: 2 }; }
fn main() -> Int {
    let d = D { x: 1 };
    put(&mut d);
    destroy d;
    0
}
