// corpus.md §5.S.6 R-noalias-hit-then-frozen ❌ R-Loan: a `noalias` hit, then a frozen-referent violation later in the run: the later violation is the run's (decision 7973)
// `g`'s `a` is written through `b` during the call (a `noalias` hit, noted), then `main` writes `n` under the live shared borrow `s` and reads through it: frozen-referent ends the run, and a run another monitor ended reports that monitor's violation, not the noted hit (`na_report`, core.md §8.24).
//~ ERROR R-Loan @6
//~ UNCHECKED violation frozen-referent
fn g(a: &mut Int, f: fn() -> Unit) -> Int { *a = 1; f(); *a }
fn main() -> Int { let n = 0; let a = &mut n; let b = a; let v = g(a, || -> Unit { *b = 2 }); let s = &n; n = 5; v +% *s }
