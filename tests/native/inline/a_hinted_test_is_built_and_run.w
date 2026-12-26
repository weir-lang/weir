// A `#[test]` function takes a hint as any function does (ruling 6 as amended): its instance's
// `define` carries it when it is the binary's root (`weir test --native`), and it runs there as
// interpreted.
// Replaces tests/native/inline.rs `a_hinted_test_is_built_and_run`.
fn twice(x: Int) -> Int { x +% x }
#[test]
#[inline(never)]
fn doubles[p: Panic]() -> Unit { if twice(21) == 42 { event("doubled") } else { p.panic("no") } }
fn main() -> Int { 0 }

//> outcome: value 0
//> trace:
