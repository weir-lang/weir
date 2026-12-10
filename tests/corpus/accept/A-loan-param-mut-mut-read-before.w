// corpus.md §5.S.2 A-loan-param-mut-mut-read-before ✅ value 0: R-loan-param-mut-mut-reborrow-write's neighbour, `**v` read before the write through `**x`
// The write ends `v`'s loan, and nothing uses `v` after it.
//~ OUTCOME value 0
fn f(x: &mut &mut Int) -> Int { let v = &*x; let k = **v; **x = 5; k }
fn main() -> Int { let n = 0; let m = &mut n; f(&mut m) }
