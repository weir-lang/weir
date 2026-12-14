// corpus.md §5.K.90 R-call-store-through-rc ❌ R-Escape, W-Type, R-Spawn: a callee may store a borrow through the `&mut` an `Rc` behind `&` holds (decision 775)
// (kills `src/check/index.rs:1537:13: delete match arm Ty::RRef(_, t) | Ty::Gen(_, t) | Ty::Rc(Count::Plain, _, t) in Index<'p>::interior_mut_borrow_in`) As R-call-store-through-interior-or-box's `viam`, through an `Rc`: a plain `Rc`'s payload stays writable behind `&` (an `Arc`'s does not, W-Type clause 15). The store in `viarc` lands where the `&mut` points, `s1`, not in the `Rc` cell (R-Store clauses 1, 3; R-Store there until decision 11850), and is W-Type. Unchecked, `s1.r` is read after `inner` ends.
//~ ERROR W-Type @9
//~ ERROR R-Escape @14
//~ ERROR R-Spawn @14
//~ UNCHECKED violation borrow-liveness
struct S: forget { r: &Int }
struct W: forget { m: &mut S }
fn viarc(h: &Rc[_] W, src: &Int) -> Unit { (**h).m.r = src }
fn main[al: Alloc, fr: Free]() -> Int {
    let outer = 0;
    let s1 = S { r: &outer };
    let c = rc[al](W { m: &mut s1 });
    { let inner = 1; viarc(&c, &inner); };
    destroy c;
    *s1.r
}
