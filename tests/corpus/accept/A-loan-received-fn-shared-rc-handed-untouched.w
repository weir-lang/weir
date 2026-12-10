// corpus.md §5.S.2 A-loan-received-fn-shared-rc-handed-untouched ✅ value 0: a function receiving `x: & &Rc[heap] S2` hands it on to a callee of the same signature that does nothing; the hand-on ended the entry loan of `**x` (R-Loan clause 15), which `f`'s caller ended itself as it handed `&rb` on (decision 7147), until decision 7770 deleted entry loans of shared positions
// Was R-Loan at both declarations: `g`'s exit read its entry loan as one the body stored, and `f`'s read the entry loan its hand-on ended as one the caller would read after it, though every caller handing a shared borrow through which a handle reaches an `&mut` ended its own loans there (`end_own_loans`, since deleted). Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn g(x: & &Rc[heap] S2) -> Int { 0 }
fn f(x: & &Rc[heap] S2) -> Int { g(x) }
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&rb);
    destroy b;
    v
}
