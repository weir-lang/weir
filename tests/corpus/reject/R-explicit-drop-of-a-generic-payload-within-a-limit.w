// corpus.md §5.K.208 R-explicit-drop-of-a-generic-payload-within-a-limit ❌ W-ExplicitDrop: `rt` never destroys `x`, the one fault: a function that ends no owner asks nothing of the limit it runs within, whatever its parameter owns
// Found by breaking the self-hosted check: with a mutant of `ends_owner` (row.weir) it told otherwise, and no other case showed it.
//~ ERROR W-ExplicitDrop @7
//~ UNCHECKED outcome
limit quiet = names only {};
struct Wr<T>: destruct { a: &Arena, t: T }
fn rt<T>(x: Wr<T>) -> Unit within quiet {}
fn main[al: Alloc]() -> Int {
    let a0 = arena[al]();
    let a = arena[al]();
    rt<Arena>(Wr<Arena> { a: &a0, t: a });
    0
}
