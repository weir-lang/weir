// corpus.md §5.K.197 R-model-frozen-ref-callee-poke-read ❌ W-Type, R-Spawn: a caller reads through `w = &b` after handing it to a callee that writes through the cell's `&mut n` (hole 6724)
// W-Type rejects `poke`'s write, an `&mut` reached through the cell being read-only there (W-Type clause 15), the one report. Until decision 7770 deleted `end_own_loans`, R-Loan also reported `*(*w).r` after the call: `poke(w)` handed on a shared borrow reaching an `&mut` through a handle, a writer of what `w` freezes, which ended `w`'s own shared loan. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @7
//~ ERROR R-Spawn @13
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn poke(h: &Ref[_] S2) -> Unit { *(*h).r = 5 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let b = alloc_ref(a, S2 { r: &mut n });
    let w = &b;
    poke(w);
    *(*w).r
}
