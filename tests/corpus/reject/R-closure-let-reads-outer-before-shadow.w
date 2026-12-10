// corpus.md §5.K.147 R-closure-let-reads-outer-before-shadow ❌ R-Loan: a closure's `let q = *q` reads the outer borrow `q = &n` before it binds its own `q`, so the closure captures it, and handing it on beside `&mut n` is R-Loan (decision 7746)

// A use before the body's own binding of a name is the outer binding's (`check::free_names`): A-closure-let-shadows-borrow is the spelling whose `let` reads nothing outside, which checks. Unchecked, the closure writes `n` through `run`'s `noalias` parameter `p` and reads it through the captured `q` during `run`'s activation: the `noalias` monitor (decision 7971; before it no monitor fired).
//~ ERROR R-Loan @11
//~ UNCHECKED violation noalias
fn run(f: fn(&mut Int) -> Unit, p: &mut Int) -> Unit { f(p) }
fn main() -> Int {
    let n = 0;
    let q = &n;
    let x0 = *q;
    run(|p: &mut Int| -> Unit { let q = *q; *p = q; }, &mut n);
    x0
}
