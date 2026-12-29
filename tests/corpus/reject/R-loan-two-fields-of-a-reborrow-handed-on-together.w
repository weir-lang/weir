// corpus.md §5.K.208 R-loan-two-fields-of-a-reborrow-handed-on-together ❌ R-Loan: `s.w` and `s.p` hold two fields of one reborrow of `k`, and a literal takes the shared one before the other is used
// Found by breaking the self-hosted check: with a mutant of `Lending::target` (excl.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Loan @9
//~ UNCHECKED outcome
struct P: forget { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Int }
fn us(s: S) -> Int { 0}
struct SX: forget { p: &Int, w: &mut Int }
fn f(k: &mut P, s: SX) -> Int { let a = &mut *k; s.w = &mut a.x; s.p = &a.y; us(S { p: s.p, w: s.w }) }
fn main() -> Int { 0}
