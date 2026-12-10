// corpus.md §5.S.2 R-loan-generic-mut-callback-shape ❌ R-Loan: R-loan-generic-mut-callback's callback changes the variant a payload borrow is into (hole 6584)
// The closure `apply` hands `&mut o` to writes `None` over `o`, whose `Some` payload `x` borrows. The call writes everything through `&mut o`, and may change a shape behind it, as its parameter is declared at a type parameter its callback sees (decision 6584): `x`'s loan ends (R-Loan clause 15) and `*x` is R-Loan. Before 6584 the call kept that shape, and unchecked, `*x` reads into the variant that is gone (shape).
//~ ERROR R-Loan @11
//~ UNCHECKED violation shape
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main() -> Int {
    let o = Some<Int>(5);
    match &o {
        Some(x) => {
            let n = apply<&mut Option<Int>>(&mut o, |p: &mut Option<Int>| -> Int { *p = None<Int>(); 0 });
            *x +% n
        },
        None => 0,
    }
}
