// corpus.md §5.S.2 R-loan-generic-mut-callback-twice ❌ R-Loan: R-loan-generic-mut-callback through two generic callees, each seeing `x` only at its own type parameter (hole 6584)
// `apply2<U>` hands its `U` to `apply<U>` with its callback: `apply2`'s callback parameter names `U`, so the call of `apply2<&mut Int>` writes everything through `&mut o` (decision 6584) and `*t` is R-Loan; unchecked, frozen-referent observes the closure's write.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn apply2<U>(x: U, f: fn(U) -> Int) -> Int { apply<U>(x, f) }
fn main() -> Int {
    let o = 5;
    let t = &o;
    let n = apply2<&mut Int>(&mut o, |p: &mut Int| -> Int { *p = 6; *p });
    let m = *t;
    n +% m
}
