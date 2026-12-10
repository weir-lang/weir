// corpus.md §5.S.4 A-loan-reborrow-read-before-one-arg ✅ value 0: R-loan-use-ends-reborrow-one-arg's neighbour, the reborrow `w = &*m` read before `m` is used again (decision 7200)
// Differs from R-loan-use-ends-reborrow-one-arg in one thing: `t = *w` before the use of `m`, so the reborrow is dead when that use ends it, as Rust's NLL has it.
//~ OUTCOME value 0
struct S: forget { a: &Int, m: &mut Int }
fn f(s: S) -> Int { *s.m = 5; *s.a }
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let w = &*m;
    let t = *w;
    f(S { a: &t, m: m })
}
