// A struct without a `drop` block holding an `Rc` or an arena owner: its glue destroys the field
// exactly once.
// Replaces tests/native.rs `glue_destroys_rc_and_arena_fields_once_differential`.
struct B: destruct { x: Int } drop { event("b") }
struct L: destruct { x: Int, b: Rc[home] B }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let b = with t { rc[t.alloc](B { x: 1 }) };
    let c = rc_clone(&b);
    let l = L { x: 2, b: b };
    destroy[] l;
    event("mid");
    destroy[] c;
    destroy t
}

//> outcome: value ()
//> trace: mid, b
