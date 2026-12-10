// corpus.md §5.S.7 A-state-slot-loan-borrow-after ✅ value 22: R-state-slot-loan-read's borrow taken after the perform, then read
// The accepted neighbour of R-state-slot-loan-read: no write through the state follows `s`, so nothing ends it (decision 9080).
//~ OUTCOME value 22
effect Wr { tail op wr() -> Unit; }
handler HW(mut h: &mut &mut Int) for Wr { tail wr() { **self.h = 22; () } }
fn main() -> Int {
    let n = 1;
    let t0 = &mut n;
    with w = HW(&mut t0) {
        w.wr();
        let s = &*t0;
        *s
    }
}
