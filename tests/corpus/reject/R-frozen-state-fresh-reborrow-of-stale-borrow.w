// corpus.md §5.S.2 R-frozen-state-fresh-reborrow-of-stale-borrow ❌ R-HandOut, R-Loan, W-Type, R-SharedState: `q = s.peek()` of a `shared` `s` holding `&*g`, `g` lent through a `shared` `e`'s state; after `s.noop()` and `w = e.get()`, `p = &**q`, then `*w = 5`, then `*p`
// `q` is stale (`s` entered since), so nothing past it is frozen, but where the walk lies is kept (`Lies::Open`, outside any handle's storage): `p`, taken after both entries, is fresh and freezes `x` as a borrow made outside the state would. Frozen-referent at `*p`; under the mutant swapping the stale zone's `Freeze::Open` and `Freeze::Handle(None)`, `p` lay past a handle and the run ended `value 5` (decision 7844).
//~ ERROR R-HandOut @10
//~ ERROR W-Type @10
//~ ERROR R-HandOut @12
//~ ERROR R-SharedState @12
//~ ERROR R-Loan @22
//~ UNCHECKED violation frozen-referent
effect Get { tail op get() -> &mut Int; }
handler H(mut m: &mut Int) for Get shared { tail get() { &mut *self.m } }
effect Rd { tail op peek() -> &&Int; tail op noop() -> Unit; }
handler S(mut r: &Int) for Rd shared { tail peek() { &self.r } tail noop() { } }
fn main() -> Int {
    let x = 1;
    with e = H(&mut x) {
        let g = e.get();
        with s = S(&*g) {
            let q = s.peek();
            s.noop();
            let w = e.get();
            let p = &**q;
            *w = 5;
            *p
        }
    }
}
