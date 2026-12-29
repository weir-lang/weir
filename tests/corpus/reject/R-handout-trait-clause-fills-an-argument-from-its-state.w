// corpus.md §5.K R-handout-trait-clause-fills-an-argument-from-its-state ❌ R-HandOut: the clause of a trait op puts in `*o` what a field of its handler borrows, and the row of the op names no effect that lends
//~ ERROR R-HandOut @7
//~ UNCHECKED violation borrow-liveness
enum Sl2: forget { Some2(&mut &Int), None2 }
effect Tr<Self_> { tail op fill(s: &mut Self_, o: &mut Sl2) -> Unit row {}; }
fn reb(p: &mut &Int) -> &mut &Int { p }
handler TH[fr: Free](k: Box[_] &mut &Int) for Tr<Int> { tail fill(s: &mut Int, o: &mut Sl2) { *o = Some2(reb(*self.k)) } finally { let b = self.k; destroy b } }
fn g[t: Tr<Int>]() -> Unit { let y = 5; let s = 0; let o = None2; t.fill(&mut s, &mut o); match o { Some2(q) => { *q = &y; () }, None2 => () } }
fn main[al: Alloc, fr: Free]() -> Int { let z = 1; let r = &z; with t = TH[fr](new[al] (&mut r)) { g[t]() }; let w = 9; *r }
