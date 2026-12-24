// corpus.md §5.S.4 R-loan-operand-behind-stored-capability ❌ R-Loan: as R-loan-operand-behind-stored-write, the callee storing through an `&mut P` that a capability it is handed lends
//~ ERROR R-Loan @21
// A capability may lend storage as another operand does (R-Store clauses 4, 15; decision 15832).
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct P: forget { f: &Tok, n: Int }
effect Gm { tail op gm() -> &mut P; tail op rd() -> Int; }
fn reb(b: &mut P) -> &mut P { b }
handler GH[fr: Free](k: Box[_] &mut P) for Gm {
    tail gm() { reb(*self.k) }
    tail rd() { (*(**self.k).f).x }
    finally { let b = self.k; destroy b }
}
fn touch[c: Gm](a: &mut Mb) -> Unit { let q = c.gm(); (*q).f = &*(*a).m; }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = Tok { x: 7 }; let u = Tok { x: 4 };
    let t = Mb { m: &mut u }; let p = P { f: &z, n: 0 };
    with c = GH[fr](new[al] (&mut p)) {
        touch[c](&mut t);
        t.m.x = 5; c.rd() }
}
