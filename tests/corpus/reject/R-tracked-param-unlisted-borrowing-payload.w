// corpus.md §5.K.50 R-tracked-param-unlisted-borrowing-payload ❌ W-Type, R-Store: `alloc_ref` through a borrowed tracked owner stores a type its parameter's list lacks, or a destructible value that borrows, whose origin no bound owner confines
// (kills `src/check/builtins.rs:750:29: replace == with != in Checker<'p>::check_released_payload`, `src/check/builtins.rs:750:66: replace == with != in Checker<'p>::check_released_payload`, `src/check/builtins.rs:777:18: replace match guard self.release_reads(t) && !origins.is_empty() with false in Checker<'p>::check_released_payload`) A-tracked-param-release-list's neighbour. Static only.
//~ ERROR W-Type @8
//~ ERROR R-Store @9
struct D: destruct { n: Int } drop { event("d") }
struct E: destruct { n: Int } drop { event("e") }
struct F: destruct { r: &Int } drop { event("f") }
fn put(p: &Tracked[D]) -> Unit { let r = alloc_ref(p, E { n: 1 }); () }
fn put2(p: &Tracked[F], x: &Int) -> Unit { let r = alloc_ref(p, F { r: x }); () }
fn main() -> Unit { () }
