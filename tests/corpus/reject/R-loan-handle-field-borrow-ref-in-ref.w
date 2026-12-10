// corpus.md §5.S.2 R-loan-handle-field-borrow-ref-in-ref ❌ W-Type: R-loan-handle-field-borrow-ref two handles deep: `y = &(*(*q).c).r` of a region cell held in a region cell's payload, written and read (decision 7210)
// W-Type rejects the write through the inner cell's `&mut n` (W-Type clause 15), the one report: R-Loan's at `**y`, where `handle_holder` resolved the inner cell to the outer one's holder for the write and for `y`'s loan alike (`behind_loan`), went with decision 7770. Unchecked, frozen-referent fires at `**y`.
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
struct R3: forget { c: Ref[home] S2 }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let a = arena[al]();
    let q = alloc_ref(a, R3 { c: alloc_ref(a, S2 { r: &mut n }) });
    let y = &(*(*q).c).r;
    *(*(*q).c).r = 5;
    **y
}
