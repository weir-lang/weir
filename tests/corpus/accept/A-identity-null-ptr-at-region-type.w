// corpus.md §5.D.1 A-identity-null-ptr-at-region-type ✅ `let p: Ptr[heap] P = ptr_null<P>()`: a null pointer has no allocation, so `region-identity` checks no region for it (value 1)
// Decision 12877 (a mutant of the review's diff survived without it). A pointer is walked at its type only where it has an allocation (`backed`); a null or foreign address names none.
//~ OUTCOME value 1
struct P: forget copy { x: Int }
fn main() -> Int {
    let p: Ptr[heap] P = ptr_null<P>();
    if ptr_is_null(p) { 1 } else { 0 }
}
