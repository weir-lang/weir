// corpus.md §5.S.7 R-state-slot-loan-read ❌ R-Loan: handler state holds `&mut t0`, the body borrows `n` through the `&mut` held in `t0`, a clause writes `n` through the state, and the borrow is read after
// The state's own exclusive loan is `&mut t0`; `&mut n` is held in the storage it lends, so `s = &*t0` is the body's own borrow, not one taken through the state, and entering `w` ends it (R-Loan clause 25, decision 9080; the base kept it, as taken through an `&mut` the instance reaches). Unchecked, the read of `*s` meets `n` written by the clause: frozen-referent (the reborrow hunt's witness, decision 9040).
//~ ERROR R-Loan @13
//~ UNCHECKED violation frozen-referent
effect Wr { tail op wr() -> Unit; }
handler HW(mut h: &mut &mut Int) for Wr { tail wr() { **self.h = 22; () } }
fn main() -> Int {
    let n = 1;
    let t0 = &mut n;
    with w = HW(&mut t0) {
        let s = &*t0;
        w.wr();
        *s
    }
}
