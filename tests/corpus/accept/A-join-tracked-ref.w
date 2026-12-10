// corpus.md §5.K.14 A-join-tracked-ref ✅ W-Type

// Cells of one tracked arena `t` holding owners with disjoint release lists join to `Ref[t] Tracked[A, B]` (value `()`). (kills `src/check/mod.rs:151:45: replace match guard r == q with false in bound_ty`, `src/check/mod.rs:151:47: replace == with != in bound_ty`)
//~ OUTCOME value ()
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn peek(r: Ref[_] Tracked[A, B]) -> Unit { () }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let u = tracked_arena[al]();
    let v = tracked_arena[al]();
    let x = alloc_ref(u, A { x: 1 });
    let z = alloc_ref(v, B { x: 2 });
    let p = alloc_ref(t, u);
    let q = alloc_ref(t, v);
    let r = if coin() { p } else { q };
    peek(r);
    destroy t
}
//| let p = alloc_ref(t, u);
//| let q = alloc_ref(t, v);
//| let r = if coin() { p } else { q };
//| peek(r)
