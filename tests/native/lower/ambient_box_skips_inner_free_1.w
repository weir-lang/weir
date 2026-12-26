// Destroying a `Box[_]` frees it through the `Free` serving the ambient region, never through an
// inner `Free` handler serving a region of its own (both opt levels match the interpreter).
// Replaces tests/native.rs `ambient_box_skips_inner_free_differential`.
struct N: forget { x: Int }
handler Leak for Free { tail free(p: Mem[_]) { discard p; event("leak") } }
fn main[al: Alloc, fr: Free]() -> Int {
    let p: Box[_] N = new[al] N { x: 1 };
    with f = Leak { destroy p };
    0
}

//> outcome: value 0
//> trace:
