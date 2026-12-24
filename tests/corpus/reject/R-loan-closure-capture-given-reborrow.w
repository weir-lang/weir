// corpus.md §5.K.155 R-loan-closure-capture-given-reborrow ❌ R-Loan: a closure reads `&*b` and writes through `r`, which may be given `&mut **b` before the call: `&*b` lends `*b`, never a shape (R-Store clause 9; decision 16260)
//~ ERROR R-Loan @8
//~ UNCHECKED violation frozen-referent
struct K: forget { x: Int }
fn ap(f: fn() -> Int) -> Int { f() }
fn go(b: &mut &mut K) -> Int {
    let a = K { x: 1 }; let r = Some<&mut K>(&mut a);
    let f = || -> Int { let s = &*b; match &mut r { Some(e) => { (**e).x = 5; }, None => () }; (**s).x };
    let pr = &mut r;
    match &mut *pr { Some(e) => { *e = &mut **b; }, None => () };
    ap(f)
}
fn main() -> Int { let i = K { x: 2 }; let b = &mut i; go(&mut b) }
