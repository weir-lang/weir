// corpus.md §5.K.147 A-closure-let-shadows-borrow ✅ R-Loan: a `let` in a closure spelled like an outer borrow binds a local of the body, no capture: handing the closure on beside `&mut n` is fine, in `shadowed` as in its renamed twin `renamed` (decision 7746; value 10)

// The closure's `q` is bound by its own `let` before any use, so its body takes nothing named `q` from outside (`check::free_names`) and holds no loan of `n`. Before decision 7746 every name the body mentioned was a capture, so the closure held `q = &n` and the call was R-Loan; R-closure-let-reads-outer-before-shadow is the spelling whose `let` reads the outer `q` first, which stays rejected.
//~ OUTCOME value 10
fn run(f: fn(&mut Int) -> Unit, p: &mut Int) -> Unit { f(p) }
fn shadowed() -> Int {
    let n = 0;
    let q = &n;
    let x0 = *q;
    run(|p: &mut Int| -> Unit { let q = 5; *p = q; }, &mut n);
    x0 +% n
}
fn renamed() -> Int {
    let n = 0;
    let q = &n;
    let x0 = *q;
    run(|p: &mut Int| -> Unit { let z = 5; *p = z; }, &mut n);
    x0 +% n
}
fn main() -> Int { shadowed() +% renamed() }
