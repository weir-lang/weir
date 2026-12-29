// corpus.md §5.K.208 A-loan-lending-terminal-throw-inside-a-guard ✅ R-Loan: a guard reads a loan that the code it guards ended, and the only abort it could answer is a `terminal` one, which runs no guard (value 4)
// Found by breaking the self-hosted check: with a mutant of `leads` (origin.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 4
handler Die[x: Process] for Throw { terminal throw(m: Str) { x.abort() } }
fn h[t: Throw { throw: terminal }](k: Int) -> Int { if k < 3 { t.throw("neg") } else { k } }
fn f[t: Throw { throw: terminal }](o: &mut Int) -> Int { let x = 1; let r = &x; { x = 4; h[t](x) } on_abort { *o = *r; } }
fn main[p: Process]() -> Int { let o = 0; let n = with d = Die[p] { f[d](&mut o) }; n +% o }
