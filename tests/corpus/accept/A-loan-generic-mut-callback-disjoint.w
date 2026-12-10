// corpus.md §5.S.2 A-loan-generic-mut-callback-disjoint ✅ value 13: R-loan-generic-mut-callback's neighbour, the `&mut` handed at the type parameter lending a field the live shared loan does not overlap
// `apply` hands `&mut s.b` to its callback, so the call writes everything below `s.b` (decision 6584); `t = &s.a` borrows a distinct field (R-Loan clause 14), which that write does not end, and `*t` reads 1 beside the 12 the closure wrote.
//~ OUTCOME value 13
struct S: forget { a: Int, b: Int }
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main() -> Int {
    let s = S { a: 1, b: 2 };
    let t = &s.a;
    let n = apply<&mut Int>(&mut s.b, |p: &mut Int| -> Int { *p = 12; *p });
    let m = *t;
    n +% m
}
