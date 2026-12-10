// corpus.md §5.W.3 A-ensures-closure-return ✅ R-EnsureFact: a closure's `return` returns from the closure, so `f`'s declared `result <= 2` is owed by `f`'s own tail alone, not by the closure's `return x` its body runs where `g(n)` is called
//~ OUTCOME value 7
fn f(n: usize) -> usize ensures result <= 2 {
    let g = |x: usize| -> usize { if x > 100usize { return x } else { 0usize } };
    let r = g(n);
    if n < 3usize { n } else { 2usize }
}
fn main() -> usize { let a = array_repeat(7usize, 3usize); array_get(&a, f(500usize)) }
