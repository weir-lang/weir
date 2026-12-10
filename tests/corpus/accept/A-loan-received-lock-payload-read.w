// corpus.md §5.S.2 A-loan-received-lock-payload-read ✅ value 0: R-loan-received-lock-payload-exit's neighbour whose callback only reads (decision 7263)
// Nothing ends the loan of `**x`, so `main` reads through `rb` after. Value 0.
//~ OUTCOME value 0
struct S2: forget { r: &mut Int }
fn main[al: Alloc, l: Lock]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let rb = &b;
    let m = mutex(rb);
    let v = l.with_lock(&m, |x: &mut &Rc[heap] S2| -> Int { *(**x).r });
    let u = *(*rb).r;
    destroy b;
    v +% u
}
