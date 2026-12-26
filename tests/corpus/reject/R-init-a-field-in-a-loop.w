// corpus.md §5.K.208 R-init-a-field-in-a-loop ❌ R-Init: the loop sets one field of `s` in each turn and may take none, so `s` is made in part on one of the paths that meet at its head
// Found by breaking the self-hosted check: with a mutant of `again` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Init @8
//~ UNCHECKED outcome
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    for i in 0..2 { s.a = 1; };
    0
}
