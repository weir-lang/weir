// corpus.md §5.S.2 R-loan-generic-mut-callback-held ❌ R-Loan: R-loan-generic-mut-callback with the shared loans held in a generic `copy` struct, the mutation finding of decision 6584
// A-generic-writer-uncopied with its statements swapped (mutation seed 2494628573, mutant 149740): `t` holds `&o` twice in `Two<&Option<Int>>` when `apply` hands `&mut o` to the closure, which writes `*x` through a `match &mut`. The call writes everything through `&mut o` (decision 6584), which ends both loans (R-Loan clause 15), so `*t.a` is R-Loan; unchecked, frozen-referent observes the write under them.
//~ ERROR R-Loan @19
//~ UNCHECKED violation frozen-referent
struct Two<T: copy>: forget copy { a: T, b: T }
fn apply<T>(x: T, f: fn(T) -> Int) -> Int { f(x) }
fn main() -> Int {
    let o = Some<Int>(5);
    let t = Two<&Option<Int>> { a: &o, b: &o };
    let n = apply<&mut Option<Int>>(&mut o, |p: &mut Option<Int>| -> Int {
        match &mut *p {
            Some(x) => {
                *x = *x;
                *x
            },
            None => 0,
        }
    });
    let m = match *t.a {
        Some(x) => x,
        None => 0,
    };
    n +% m
}
