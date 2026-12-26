// corpus.md §5.K.208 R-kinds-an-enum-that-holds-a-linear-value-is-owed-a-destroy ❌ R-Kinds, W-ExplicitDrop: `E` is `destruct` over a `linear` payload, which is a fault of its declaration, and a value of it left at the scope's end is one of its own (W-ExplicitDrop)
// Found by breaking the self-hosted check: with a mutant of `owns_in` (kind.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Kinds @7
//~ ERROR W-ExplicitDrop @9
//~ UNCHECKED violation explicit-drop
struct Tok: linear { n: Int }
enum E: destruct { A(Tok) }
fn main() -> Int {
    let e = A(Tok { n: 1 });
    0
}
