// corpus.md §5.L.17 R-fn-join-meet-no-summary ❌ W-FnValue
// Callbacks from two branches have a type, the meet of their parameters' release lists (decision 266: `fn(Tracked) -> Unit`, which either branch accepts), but no summary to call through (W-FnValue).
//~ ERROR W-FnValue @8
//~ ERROR W-FnValue @9
struct A: destruct { x: Int } drop { event("a") }
struct B: destruct { x: Int } drop { event("b") }
fn pick[al: Alloc](c: Bool, f: fn(Tracked[A]) -> Unit, g: fn(Tracked[B]) -> Unit) -> Unit {
    let h = if c { f } else { g };
    h(tracked_arena[al]())
}
fn main() -> Unit { () }
