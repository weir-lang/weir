// corpus.md §5.S.7 A-state-slot-loan-read-before ✅ value 1: R-state-slot-loan-read's borrow read before the perform whose clause writes `n`
// The accepted neighbour of R-state-slot-loan-read: `s`, ended by entering `w`, is dead by then (decision 9080).
//~ OUTCOME value 1
effect Wr { tail op wr() -> Unit; }
handler HW(mut h: &mut &mut Int) for Wr { tail wr() { **self.h = 22; () } }
fn main() -> Int {
    let n = 1;
    let t0 = &mut n;
    with w = HW(&mut t0) {
        let s = &*t0;
        let v = *s;
        w.wr();
        v
    }
}
