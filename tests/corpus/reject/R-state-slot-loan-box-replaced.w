// corpus.md §5.S.7 R-state-slot-loan-box-replaced ❌ R-Loan: handler state holds a struct holding `&mut t0`, `t0` the `&mut` to a box; the body borrows the box's contents exclusively through `t0`, the clause replaces and destroys the box, and the body writes through its borrow
// As R-state-slot-loan-read, the state made before the `with` and moved in: `e = &mut **t0` is the body's own, which entering `w` ends (R-Loan clause 25, decision 9080). Unchecked, `*e = 3` writes the destroyed box: object-liveness, a use after free (the base accepted it; the native `-O` binary returned 3; decision 9040).
//~ ERROR R-Loan @15
//~ UNCHECKED violation object-liveness
struct W: forget { m: &mut &mut Box[heap] Int }
effect Wr { tail op wr() -> Unit; }
handler HW[al: Alloc[heap]](mut h: W) for Wr { tail wr() { let nb = new[al] (22); let o = replace(&mut **self.h.m, nb); destroy[al] o; () } }
fn main[al: Alloc]() -> Int {
    let n = new[al] (1);
    let t0 = &mut n;
    let t1 = W { m: &mut t0 };
    let rv = with w = HW[al](t1) {
        let e = &mut **t0;
        w.wr();
        *e = 3;
        *e
    };
    destroy[al] n;
    rv
}
