// Decision 14977: an arena a call returns, passed by value with no region its caller names, gets a
// region of its own in the callee, which allocates in it and destroys it.
// Replaces tests/native.rs `an_arena_passed_straight_from_a_call_has_a_region_in_its_callee`.
struct D: forget copy { v: Int }
fn mk[al: Alloc]() -> Arena { arena[al]() }
fn k<r: region>(a: Arena[r]) -> Int {
    let x = alloc_ref(a, D { v: 1 });
    let n = x.v;
    destroy a;
    n
}
fn main[al: Alloc]() -> Int { k(mk[al]()) }

//> outcome: value 1
//> trace:
