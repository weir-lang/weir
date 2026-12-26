// Decision 14977: an arena a call returns, passed by value with no region its caller names, gets a
// region of its own in the callee, which allocates in it and destroys it.
// Replaces tests/native.rs `an_arena_passed_straight_from_a_call_has_a_region_in_its_callee`.
struct D: destruct { v: Int } drop { event("d") }
fn mk[al: Alloc]() -> Tracked[D] { tracked_arena[al]() }
fn k(a: Tracked[D]) -> Int {
    let x = alloc_ref(a, D { v: 1 });
    destroy a;
    2
}
fn main[al: Alloc]() -> Int { k(mk[al]()) }

//> outcome: value 2
//> trace: d
