// corpus.md §5.D.1 A-loan-op-runs-a-closure-whose-capture-was-set-apart ✅ `r` is made a borrow of `c`, which the closure does not read, before the op runs it
//~ OUTCOME value 2
effect T { tail op t(f: fn() -> Int) -> Int; }
handler TH for T { tail t(f: fn() -> Int) { f() } }
fn main() -> Int {
    let a = 1;
    let b = 2;
    let c = 3;
    let r = &mut a;
    let f = || -> Int { *r = 5; b };
    r = &mut c;
    with t = TH { t.t(f) }
}
