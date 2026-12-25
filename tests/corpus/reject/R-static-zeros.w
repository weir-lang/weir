// corpus.md §5.V R-static-zeros ❌ W-Static: a `static` starts as zeros, so a type whose zeros are no value, or a value that says something, is refused at the type
// An `Option` declares `Some` first: its zeros would be `Some(0)`, not `None` (line 8). A `Str` (line 9), and an array of a struct holding a box (line 11), have no value of zeros. An enum whose first variant is empty is admitted (line 12).
//~ ERROR W-Static @8
//~ ERROR W-Static @9
//~ ERROR W-Static @11
//~ UNCHECKED ill-formed
enum Slot: destruct { Empty, Taken(Box[heap] Int) }
static fd: Option<i32>;
static name: Str;
struct Holds: destruct { n: Int, b: Box[heap] Int }
static many: Array[4] Holds;
static rows: Array[4] Slot;
fn main() -> Int { let p = fd(); if ptr_is_null(p) { 0 } else { 1 } }
