// corpus.md §5.S.2 R-loan-handle-copy-self-result-read ❌ W-Type: R-loan-handle-copy-self-result-written with `*q` read instead of written: `s = &*(*self.h).r` is held while `self.h` is handed to `get`
// W-Type rejects `get`'s copy of the `&mut` out of storage reached past the handle (W-Type clause 15), the one report. Before decision 7770, handing `self.h` ended `s`'s loan by its type, not by what the callee does (R-Loan clause 15), whether `get`'s result was written or read, as for a parameter. A precision loss, not a hole: unchecked, value 0 (handle-copy matrix row `rc-self-ret-r-shb`). Accepted between decision 7130's landing and decision 7374's fix, which is the window decision 7383's triage wrote it in (decision 7384).
//~ ERROR W-Type @5
struct S2: forget { r: &mut Int }
fn get(y: &Rc[heap] S2) -> &mut Int { (*y).r }
effect Poke { tail op poke() -> Int; }
handler HP(mut h: &Rc[heap] S2) for Poke {
    tail poke() {
        let s = &*(*self.h).r;
        let q = get(self.h);
        let t = *q;
        *s +% t
    }
}
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let v = with c = HP(&b) { c.poke() };
    destroy b;
    v
}
