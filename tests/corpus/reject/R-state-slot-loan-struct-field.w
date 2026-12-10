// corpus.md §5.S.7 R-state-slot-loan-struct-field ❌ R-Loan: R-state-slot-loan-read with the `&mut` to `n` held in a field of a struct by value, the state holding `&mut t0.r`
// The state's own loan is `&mut t0.r`; `s = &*t0.r` is taken through the `&mut n` held there, the body's own, which entering `w` ends (R-Loan clause 25, decision 9080). Unchecked: frozen-referent at the read.
//~ ERROR R-Loan @14
//~ UNCHECKED violation frozen-referent
struct S: forget { r: &mut Int }
effect Wr { tail op wr() -> Unit; }
handler HW(mut h: &mut &mut Int) for Wr { tail wr() { **self.h = 22; () } }
fn main() -> Int {
    let n = 1;
    let t0 = S { r: &mut n };
    with w = HW(&mut t0.r) {
        let s = &*t0.r;
        w.wr();
        *s
    }
}
