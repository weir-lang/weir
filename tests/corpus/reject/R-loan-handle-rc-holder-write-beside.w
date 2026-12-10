// corpus.md §5.S.2 R-loan-handle-rc-holder-write-beside ❌ R-Loan, W-Type: a write through the `&mut n` an `Rc` holds, reached through `w = &b`, under a live `s = &n` (hole 6723)
// W-Type rejects the write through `w` (read-only past the handle, W-Type clause 15); R-Loan reports `s = &n` ending `b`'s `&mut n`. R-Loan's report at `*s`, where `handle_holder` landed the write on `n` rather than `b`, went with decision 7770. Before decision 6723 the write landed on `b` and `*s` read 5.
//~ ERROR R-Loan @11
//~ ERROR W-Type @12
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let s = &n;
    let w = &b;
    *(*w).r = 5;
    let x = *s;
    destroy b;
    x
}
