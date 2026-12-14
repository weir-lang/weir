// corpus.md §5.S.2 R-type-walk-backedge-rc-callee ❌ W-Type, R-Spawn: R-type-walk-backedge-ref-arg through an `Rc`, inside the callee: `rd(h: &X)` borrows `n` through `h` and the `Rc`, hands `h` to `wr`, which writes `n`, then reads (hole 7283)
// W-Type rejects `wr`'s write, an `&mut` reached through the `Rc` being read-only there (W-Type clause 15), the one report. Until decision 8030 handing the shared borrow `h` on was a writer of what `h` reaches past the `Rc` as well, which ended `p`'s loan `&(*h).back`, so `*p` was R-Loan too; until decision 7770 the loan was `h`'s entry loan of its referent (`param_loan`, decision 6724), taken as `handle_mut_borrow(&X)` held, which the old cut answered `false` (hole 7283). Unchecked, frozen-referent at the read.
//~ ERROR W-Type @8
//~ ERROR R-Spawn @12
//~ ERROR R-Spawn @20
//~ UNCHECKED violation frozen-referent
struct X: destruct { back: Option<Rc[heap] X>, m: &mut Int }
fn wr(h: &X) -> Int { match &(*h).back { Some(q) => { *(*q).m = 5; 0 }, None => 0 } }
fn rd(h: &X) -> Int {
    let zero = 0;
    let p = match &(*h).back { Some(q) => &*(*q).m, None => &zero };
    let o = wr(h);
    *p
}
fn main[a: Alloc, f: Free]() -> Int {
    let n = 0;
    let k = 0;
    let x0 = rc[a](X { back: None<Rc[heap] X>, m: &mut n });
    let x1 = X { back: Some<Rc[heap] X>(x0), m: &mut k };
    let t = rd(&x1);
    destroy[f] x1;
    t
}
