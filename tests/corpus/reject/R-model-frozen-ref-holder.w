// corpus.md §5.K.197 R-model-frozen-ref-holder ❌ W-Type: a write through the `&mut n` an `alloc_ref` cell holds, under a shared borrow of the local holding the `Ref`, then a read through that borrow; unchecked, the frozen-referent monitor fires at the read, in Kernel W (`enterZone` carrying the borrow's stamp into the cell, `Zone.through` resuming it at the `&mut`) as in the interpreter
// `w = &q` freezes what the `&mut n` stored in `q`'s cell reaches (decision 6701: the cell is past a handle, the `&mut` was made outside it), so `*(*w).r` reads `n` written by `*q.r = 5`; W-Type rejects that write, the `&mut` reached through the cell being read-only (W-Type clause 15), the one report: R-Loan's line, the write ending `w`'s loan (decision 6721), was lost with decision 7770. Undo the model's stamp on `Zone.handle` and `kw`'s unchecked run ends `outcome value 5`, which `just model-diff` reports.
//~ ERROR W-Type @11
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, S2 { r: &mut n });
    let w = &q;
    *q.r = 5;
    *(*w).r
}
