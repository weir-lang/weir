// corpus.md §5.S.2 A-loan-received-fn-mut-rc-read-only ✅ value 4: R-loan-received-fn-mut-rc's neighbour, the handle's `&mut` only read (decision 7147)
// Nothing is written through the shared position below `*x`, so its entry loan is live and the caller's at the exit. Value 4.
//~ OUTCOME value 4
struct S2: forget { r: &mut Int }
fn f(x: &mut &Rc[heap] S2) -> Int {
    let k = *(**x).r;
    k +% *(**x).r
}
fn main[al: Alloc]() -> Int {
    let n = 2;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let v = f(&mut rb);
    destroy b;
    v
}
