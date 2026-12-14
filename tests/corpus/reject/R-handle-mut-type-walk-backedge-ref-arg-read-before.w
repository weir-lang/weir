// corpus.md §5.S.2 R-handle-mut-type-walk-backedge-ref-arg-read-before ❌ W-Type, R-Spawn: R-type-walk-backedge-ref-arg's former neighbour, `n` read in place before `wr(w)` writes it through the `Ref` back edge, which nothing observes: rejected all the same
// Formerly A-type-walk-backedge-ref-arg-read-before, value 3, accepted by R-Loan's precision. Under decision 82 (decision 7711) a write through an `&mut` held past a handle or in a `shared` receiver's state is rejected there, where that `&mut` is a shared borrow (K1), whether or not anything uses the target afterwards.
//~ ERROR W-Type @6
//~ ERROR R-Spawn @15
struct X: forget { back: Option<Ref[home] X>, m: &mut Int }
fn wr(h: &X) -> Int { match &(*h).back { Some(q) => { *(*q).m = 5; 0 }, None => 0 } }
fn main[a: Alloc]() -> Int {
    let n = 3;
    let k = 0;
    let ar = arena[a]();
    let x0 = alloc_ref(ar, X { back: None<Ref[ar] X>, m: &mut n });
    let x1 = X { back: Some<Ref[ar] X>(x0), m: &mut k };
    let w = &x1;
    let t = n;
    let o = wr(w);
    t +% o
}
