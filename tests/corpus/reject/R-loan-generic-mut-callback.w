// corpus.md §5.S.2 R-loan-generic-mut-callback ❌ R-Loan: an `&mut` handed at a type parameter to a callee that hands it to its callback ends a shared loan of its referent (hole 6584)
// `apply<T>` sees `x` only at `T`, but calls `f(x)`, and `f` is typed at the instantiation, `fn(&mut Int) -> Int`, whose closure writes `*p`. No footprint records that (R-Footprint: `x` is no `&mut` in `apply`'s body), so the call is taken to write everything through `&mut o` (decision 6584): activating it ends `t`'s loan `&o` (R-Loan clause 15) and `*t` is R-Loan. Before 6584 a parameter declared at a type parameter had the empty footprint, and `*t` read the 6 the closure wrote under a shared borrow, which frozen-referent observes.
//~ ERROR R-Loan @10
//~ UNCHECKED violation frozen-referent
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main() -> Int {
    let o = 5;
    let t = &o;
    let n = apply<&mut Int>(&mut o, |p: &mut Int| -> Int { *p = 6; *p });
    let m = *t;
    n +% m
}
