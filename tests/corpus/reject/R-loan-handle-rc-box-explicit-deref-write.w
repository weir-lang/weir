// corpus.md §5.S.2 R-loan-handle-rc-box-explicit-deref-write ❌ W-Type: the `Rc`'s payload is a box, dereferenced explicitly (`*(***w).r = 5`), then read through `w` (mutation triage of decision 6723: survivors loans.rs:1019 and 1026 `handle_holder`)
// W-Type rejects the write through the payload's `&mut n` (W-Type clause 15), the one report; R-Loan's at the read, where `handle_holder` found the holder through the box's dereference and the write ended `w`'s loan, went with decision 7770. Unchecked, frozen-referent reports the read.
//~ ERROR W-Type @10
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc, f: Free]() -> Int {
    let n = 0;
    let b = rc[al](new[al] S2 { r: &mut n });
    let w = &b;
    *(***w).r = 5;
    let x = *(***w).r;
    destroy[f] b;
    x
}
