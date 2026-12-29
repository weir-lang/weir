// corpus.md §5.K.208 A-loan-mutex-of-a-struct-that-holds-a-borrow ✅ R-Loan: a mutex over a struct with a `&mut` field is locked through a borrow of a borrow (value 0)
// Found by breaking the self-hosted check: with a mutant of `Kinds::walk` (kind.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn main[l: Lock]() -> Int {
    let n = 0;
    let b0 = mutex(S2 { r: &mut n }); let b = &b0;
    let w = &b;
    let x = l.with_lock(&**w, |s: &mut S2| -> Int { 0}); 0}
