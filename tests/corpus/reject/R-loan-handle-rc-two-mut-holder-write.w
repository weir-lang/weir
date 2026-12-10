// corpus.md §5.S.2 R-loan-handle-rc-two-mut-holder-write ❌ R-Loan, W-Type: an `Rc` payload holding two `&mut`s and a shared borrow, written through `w = &b` while `s = &n` is live, then `*s` (mutation triage of decision 6724: survivor loans.rs:1010 `handle_target`)
// W-Type rejects the write through `w` (W-Type clause 15); R-Loan reports the use of `w`'s `&mut n` after `s = &n` ended it. Before decision 7770, `handle_target` landed the write where the holder's exclusive loans point, `n` and `m`, never where its shared one lends (`k`). Unchecked, frozen-referent reports the read.
//~ ERROR R-Loan @14
//~ ERROR W-Type @14
//~ UNCHECKED violation frozen-referent
struct S4: forget { r: &mut Int, q: &mut Int, c: &Int }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let m = 0;
    let k = 7;
    let b = rc[al](S4 { r: &mut n, q: &mut m, c: &k });
    let w = &b;
    let s = &n;
    *(*w).r = 5;
    let x = *s;
    destroy b;
    x
}
