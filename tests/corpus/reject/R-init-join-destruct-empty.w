// corpus.md §5.K.29 R-init-join-destruct-empty ❌ R-Init, W-ExplicitDrop: a destruct local completed on one path and untouched on the other
// `d` is completed on one path only; the other path leaves it uninitialised, and a value with drop glue cannot be joined that way (block.rs `join_uninit`, `must_destroy`).
//~ ERROR R-Init @8
//~ ERROR W-ExplicitDrop @8
struct D: destruct { x: Int, y: Int } drop { event("d") }
fn main() -> Int {
    let d: D = uninit;
    if coin() { d.x = 1; d.y = 2; } else { () };
    0
}
