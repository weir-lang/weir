// corpus.md §5.S.2 R-loan-expansive-replace-self ❌ W-Type, R-Store: `replace(&mut x, y)` over `N<Int>`, which borrows `N<N<Int>>`: the places a callee may store past the ones it is handed grow a type at each step; the walk enters each once per declaration, so it ends
// R-loan-received-recursive-generic-expansive cut the stand-ins' walk; this is the walk of where the stores land (`store_reach`), which took one place again at every type it met there and did not end (found by the mutation fuzzer).
//~ ERROR W-Type @5
//~ ERROR R-Store @6
struct N<T>: destruct { a: T, r: &N<N<T>> }
fn f(x: &mut N<Int>, y: &mut N<Int>) -> Int { let m = replace(&mut x, y); 5 }
fn main() -> Int { 1 }
