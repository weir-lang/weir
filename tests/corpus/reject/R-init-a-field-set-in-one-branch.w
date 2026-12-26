// corpus.md §5.K.208 R-init-a-field-set-in-one-branch ❌ R-Init: `s.a` is set in one branch only and `s.b` after both, so `s.a` is read unset
// Found by breaking the self-hosted check: with a mutant of `joins_unset` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Init @9
//~ ERROR R-Init @11
//~ UNCHECKED ill-formed
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let s: S = uninit;
    if coin() {} else { s.a = 1; };
    s.b = 3;
    s.a +% s.b
}
