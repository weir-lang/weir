// corpus.md §5.S.2 R-loan-handle-copy-self-result-written ❌ W-Type: in a clause whose state `h: &Rc[heap] S2` borrows a handle holding `r: &mut n`, `s = &*(*self.h).r` is taken, then `q = get(self.h)` (`&mut Int`, read out of the shared borrow) written and `*s` read
// W-Type rejects `get`'s copy of the `&mut` out of storage reached past the handle (W-Type clause 15), the one report. Before decision 7770 R-Loan reported the write through `q` (its result loan was shared, `result_loan`'s `excl`, decision 7354; matrix row `rc-self-ret-w-none`) and `*s`; a result loan made exclusive by its `&mut` type alone was gone through by the write, which then ended neither (mutation survivor `loans.rs:773:43`, decision 7383; handle-copy matrix row `rc-self-ret-w-shb`). Unchecked: frozen-referent at `*s`.
//~ ERROR W-Type @6
//~ UNCHECKED violation frozen-referent
struct S2: forget { r: &mut Int }
fn get(y: &Rc[heap] S2) -> &mut Int { (*y).r }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() {
        let s = &*(*self.h).r;
        let q = get(self.h);
        *q = 5;
        *s
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with c = HP(&b) { c.poke() };
    destroy b;
    v
}
