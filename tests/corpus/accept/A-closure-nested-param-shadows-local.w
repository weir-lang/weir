// corpus.md §5.K.147 A-closure-nested-param-shadows-local ✅ R-Loan: an inner closure's parameter spelled like an outer local is no capture of it: the outer closure handed on beside `&mut n` holds no loan of `n`, in `shadowed` as in its renamed twin `renamed` (decision 7746; value 0)

// A closure takes from outside what its body names where none of its own binders is in scope (`check::free_names`). Before decision 7746 the names it took were every name its body mentions, so the outer closure captured `q = &n` through the inner closure's parameter `q`, and `run` was handed a reader of `n` beside `&mut n` (R-Loan); spelled `z`, as in `renamed`, it checked (spikes/loan-storage/m/x-nested-closure-shadow-n.w, docs/backlog.md L19 item 11).
//~ OUTCOME value 0
fn run(f: fn(&mut Int) -> Unit, p: &mut Int) -> Unit { f(p) }
fn shadowed() -> Int {
    let n = 0;
    let q = &n;
    let x0 = *q;
    run(|p: &mut Int| -> Unit { let k = |q: &mut Int| -> Unit { *q = 5 }; k(p); }, &mut n);
    x0
}
fn renamed() -> Int {
    let n = 0;
    let q = &n;
    let x0 = *q;
    run(|p: &mut Int| -> Unit { let k = |z: &mut Int| -> Unit { *z = 5 }; k(p); }, &mut n);
    x0
}
fn main() -> Int { shadowed() +% renamed() }
