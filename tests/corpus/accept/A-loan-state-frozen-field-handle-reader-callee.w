// corpus.md §5.S.2 A-loan-state-frozen-field-handle-reader-callee ✅ value 0: R-loan-state-frozen-field-handle-callee with a callee that only reads through a reborrow `&*(*self.h).r` of the payload's `&mut`, then a read through `self.h` (decision 7369)
// A reader writes nothing: no loan ends. Handing the callee the payload's `&mut` itself copies it out of the handle, W-Type since decision 7711.
struct S2: forget { r: &mut Int }
effect Poke { tail op poke() -> Int; }
handler HP(h: &Rc[heap] S2) for Poke {
    tail poke() {
        let t = rd(&*(*self.h).r);
        t +% *(*self.h).r
    }
}
fn rd(h: &Int) -> Int { *h }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let b = rc[al](S2 { r: &mut n });
    let x = with c = HP(&b) { c.poke() };
    destroy b;
    x
}
