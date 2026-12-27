// corpus.md §5.K.207 R-loan-guard-first-closure-frozen ❌ R-Loan: a closure whose body starts with a guarded block borrows `b`, which `r` was repointed to before the closure runs
// A body that begins with a guard's code is judged where the closure runs, as any other is (R-Loan clause 5, decision 16624).
//~ ERROR R-Loan @16
//~ UNCHECKED violation frozen-referent
effect G { tail op pick(m: keep &mut Int) -> &mut Int; }
handler GH for G { tail pick(m: &mut Int) { m } }
fn ap(f: fn() -> Int) -> Int { f() }
fn main() -> Int {
    let a = 1;
    let b = 2;
    let r = &mut a;
    with g = GH {
        let f = || -> Int {
            let s = { &b } on_abort { () };
            *r = 5;
            *s
        };
        r = &mut b;
        ap(f)
    }
}
