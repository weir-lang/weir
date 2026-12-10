// corpus.md §5.S.2 R-loan-inst-resume-result ❌ R-Loan: a function's result borrows `*p` through a `with` whose clause writes `*p` after its `resume` returns (hole 6580)
// `bump`'s code after `resume k(())` runs at the `with`'s exit and writes `*p` through `self.m`, so the `with`'s value `&*p` holds an ended loan when it leaves `f`. Unchecked it trips frozen-referent, in Kernel W's semantics as in the interpreter (decision 6510).
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
effect Bump { linear op bump() -> Unit; }
handler B[al: Alloc](mut m: &mut Int) for Bump { linear bump() cont k { let v = resume k(()); *self.m = 9; v } }
fn f[al: Alloc](p: &mut Int) -> &Int {
    with h = B[al](&mut *p) { h.bump(); &*p }
}
fn main[al: Alloc]() -> Int { let n = 0; let w = f[al](&mut n); *w }
