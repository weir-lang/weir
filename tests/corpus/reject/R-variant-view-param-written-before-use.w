// corpus.md §5.W.17 R-variant-view-param-written-before-use ❌ R-Loan: a variant view of `*s`, `s: &mut E`, holds the view's loan, which `*s = B(7)` ends before `&p.[f]` reads through the view
// R-variant-view-state-written-before-use's function route, with no handler (decision 11010): `match &*s { [v](p) => … }` takes the shared loan `&*s` as `match &*s { B(p) => … }` does, and `p` holds it; the write through `s` ends it, so `&p.[f]` after the write is R-Loan. Unchecked, frozen-referent reports the read of `e` through the view after `e` was written.
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
enum E: forget copy { A(Int), B(Int) }
fn f(s: &mut E) -> Int {
    let n = 0;
    comptime for v in variants<E>() {
        match &*s {
            [v](p) => comptime for f in v.fields() {
                *s = B(7);
                let r = &p.[f];
                n = n +% 1
            },
            _ => (),
        }
    };
    n
}
fn main() -> Int { let e = B(7); f(&mut e) }
