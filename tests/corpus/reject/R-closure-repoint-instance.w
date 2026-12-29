// corpus.md §5.K.34 R-closure-repoint-instance ❌ R-Loan, W-ClosureBorrow: a closure installs a handler given a capture re-pointed to `b` and a shared borrow of `b`, and is handed on though a callee may store in what it captured
//~ ERROR R-Loan @13
//~ ERROR W-ClosureBorrow @15
// The instance writes `b` through that `&mut`: storage its shared loans lend is frozen only where no `&mut` it holds may lend it (R-Loan clause 2).
//~ UNCHECKED violation frozen-referent
struct S: forget { m: &mut Int, s: &Int }
effect E { tail op go() -> Int; }
fn ap(f: fn() -> Int) -> Int { f() }
handler H(mut b: S) for E { tail go() { let v = *self.b.s; *self.b.m = 5; v } }
fn main() -> Int {
    let a = 1; let b = 2;
    let r = &mut a;
    let f = || -> Int { with h = H(S { m: r, s: &b }) { h.go(); h.go() } };
    r = &mut b;
    ap(f)
}
