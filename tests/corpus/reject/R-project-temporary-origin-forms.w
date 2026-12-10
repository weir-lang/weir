// corpus.md §5.L.16 R-project-temporary-origin-forms ❌ R-Escape
// A field read out of every kind of temporary borrows what it did: a call's, an op's and a nested literal's result, a block's and an `if`'s value, and a `match` on such a field (decision 302).
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Escape @20
//~ ERROR R-Escape @21
//~ ERROR R-Escape @22
//~ ERROR R-Escape @23
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int, o: Option<&Int> }
struct T: forget { s: S }
fn mk(x: &Int) -> S { S { r: x, o: None<&Int>() } }
effect Mk { tail op mk(x: &Int) -> S; }
handler H() for Mk { tail mk(x: &Int) { S { r: x, o: Some<&Int>(x) } } }
fn main() -> Int {
    let z = 0;
    with h = H() {
        let a = { let x = 1; mk(&x).r };
        let b = { let x = 2; h.mk(&x).r };
        let c = { let x = 3; T { s: mk(&x) }.s.r };
        let d = { let x = 4; { mk(&x) }.r };
        let e = { let x = 5; if true { mk(&x) } else { mk(&z) }.r };
        let f = { let x = 6; match h.mk(&x).o { Some(p) => p, None => &z } };
        *a +% *b +% *c +% *d +% *e +% *f
    }
}
