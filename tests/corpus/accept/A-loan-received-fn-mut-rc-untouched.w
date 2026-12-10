// corpus.md §5.S.2 A-loan-received-fn-mut-rc-untouched ✅ value 0: a function that only declares `x: &mut &Rc[heap] S2` stores nothing through `x`; its entry took a loan of the shared position below it, the caller's own borrow `&b`, until decision 7770 deleted entry loans of shared positions (decision 7147)
// Was R-Loan at the declaration ("may leave a borrow of what parameter `x` points to stored in it"): the exit check read the entry loan (`param_loan`, since deleted) as one the body stored. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn f(x: &mut &Rc[heap] S2) -> Int { 0 }
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&mut rb);
    destroy b;
    v
}
