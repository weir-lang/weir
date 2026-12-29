// corpus.md §5.K.208 R-loan-operand-lent-while-a-read-may-panic ❌ R-Loan: the second operand reads a generation-checked handle, whose fault enters the clause of `c`, which writes the `n` that the first borrows
// Found by breaking the self-hosted check: without what `panics` (entering.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Loan @8
//~ UNCHECKED outcome
struct K: forget copy { v: Int }
handler Pn(mut n: &mut Int) for Panic { raise panic(m: Str) { *self.n = 9; 0 } }
fn two(a: &Int, b: Int) -> Int { *a +% b }
fn main[al: Alloc]() -> Int { let n = 1; let p = pool[al](); let g = gen_new(p, K { v: 3 }); let w = with c = Pn(&mut n) { two(&n, (*[c] g).v) }; destroy p; w }
