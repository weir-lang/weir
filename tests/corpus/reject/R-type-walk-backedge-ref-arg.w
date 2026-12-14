// corpus.md §5.S.2 R-type-walk-backedge-ref-arg ❌ R-Loan, W-Type, R-Spawn: a callee handed `w = &x1` writes `n` through the `&mut` of the `X` that `x1`'s `Ref` back edge leads to, under `p = &n`, read after (hole 7283, found by spike)
// `X` reaches an `&mut` behind a shared borrow only through `back`, a `Ref` every copy may write through, so `has_mut_borrow(&X)` holds and handing on `w` ends the loans of what that `&mut` points to (R-Loan clause 15, decision 6581): `*p` is R-Loan. The walk asking it entered `X` as `interior_mut_borrow` and asked `has_mut_borrow` of `X` past the `Ref`; the old cut, one per walk whatever the query, answered `false` there and the program was accepted (decision 7276, probe p01). On this tree `p = &n` already ends the `&mut n` that `w` reaches (R-Loan clause 14, T1), so R-Loan is reported at the use of `w`, line 15 (decision 7303). Unchecked, frozen-referent at the read.
//~ ERROR W-Type @8
//~ ERROR R-Loan @17
//~ ERROR R-Spawn @17
//~ UNCHECKED violation frozen-referent
struct X: forget { back: Option<Ref[home] X>, m: &mut Int }
fn wr(h: &X) -> Int { match &(*h).back { Some(q) => { *(*q).m = 5; 0 }, None => 0 } }
fn main[a: Alloc]() -> Int {
    let n = 0;
    let k = 0;
    let ar = arena[a]();
    let x0 = alloc_ref(ar, X { back: None<Ref[ar] X>, m: &mut n });
    let x1 = X { back: Some<Ref[ar] X>(x0), m: &mut k };
    let w = &x1;
    let p = &n;
    let o = wr(w);
    *p
}
