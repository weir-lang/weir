// corpus.md §5.K.208 A-loan-result-through-a-param-with-an-op-between ✅ `f2` answers with a borrow of a field of what `x31` points to, taken after it wrote through another field and performed an op, and its entry says so (value 2)
// Found by breaking the self-hosted check: without what `Lending::is_borrowed` (excl.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 2
struct M: forget { m: &mut Int, k: Int }
effect E0 { tail op o2() -> Int;}
fn f2[e0: E0](x31: &mut M,) -> &mut Int { let x33 = replace(&mut *(*x31).m, bit_and(1, 5)); if e0.o2() <= x33 {} else {}; let x36 = &mut (*x31).k; x36 }
fn main() -> Int { let x37 = 2; let x38 = x37; let x55 = x38; x55 }
