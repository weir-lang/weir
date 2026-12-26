// A struct without a `drop` block holding an `Rc` or an arena owner: its glue destroys the field
// exactly once.
// Replaces tests/native.rs `glue_destroys_rc_and_arena_fields_once_differential`.
struct P: forget { x: Int }
struct Hold: destruct { o: Arena, n: Int }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let v = with a { let b = new[a.alloc] P { x: 5 }; let n = b.x; forget b; n };
    let h = Hold { o: a, n: v };
    destroy h;
    v
}

//> outcome: value 5
//> trace:
