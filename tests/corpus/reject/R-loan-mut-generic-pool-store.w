// corpus.md §5.S.4 R-loan-mut-generic-pool-store ❌ R-Loan: `put<&mut Pt>(&mut pl, &mut o)` beside `p = &o.x`, `put<T>(q: &mut Pool[r; T], x: T)`: a pool's release list names `T`, and the callee may store its `x` in the pool behind the `&mut`, so the call writes everything through `&mut o` and ends `p`'s loan (decision 14535)
// Read from the signature alone: this `put` forgets its `x`, so the run reads `*p` unharmed, a refusal on the safe side. Kernel W judged it accepted until `tyParamNames` walked a pool's release list, as weir's `ty_params` walks an owner's types. Rust refuses `&mut o` beside a live `&o.x` (E0502).
//~ ERROR R-Loan @12
struct Pt: forget copy { x: Int, y: Int }
fn put<T: forget, r: region>(q: &mut Pool[r; T], x: T) -> Unit { forget x }
fn main[al: Alloc]() -> Int {
    let pl = pool[al]();
    let o = Pt { x: 41, y: 0 };
    let p = &o.x;
    put<&mut Pt>(&mut pl, &mut o);
    destroy pl;
    *p
}
