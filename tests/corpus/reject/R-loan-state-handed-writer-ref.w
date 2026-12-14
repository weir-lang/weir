// corpus.md §5.S.2 R-loan-state-handed-writer-ref ❌ W-Type, R-Spawn: R-loan-state-handed-writer over a `Ref` cell, `h: &Ref[r] S2` not declared `mut` (hole 7374)
// W-Type rejects `fw`'s write through the cell's `&mut`, read-only there (W-Type clause 15), the one report; R-Loan's line, handing `self.h` writing the stand-in below `*self` that `s`'s loan lent, was deleted with decision 7770. Unchecked, frozen-referent fires at the read. The handler is generic, outside Kernel W: the model refuses to instantiate a handler whose field is `&Ref[_] S2` (W-Type at the `with`; finding of decision 7374), so no handle held in state is inside the fragment.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn fw(y: &Ref[_] S2) -> Unit { *(*y).r = 5 }
effect Poke { tail op poke() -> Int; }
handler HP<r: region>(h: &Ref[r] S2) for Poke {
    tail poke() {
        let s = &*(*self.h).r;
        fw(self.h);
        *s
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let ar = arena[al]();
    let b = alloc_ref(ar, S2 { r: &mut n });
    with c = HP(&b) { c.poke() }
}
