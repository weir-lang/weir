// corpus.md §5.S.6 A-rc-holder-finally-payload-write ✅ value 5: an instance whose state borrows into `q`'s payload, which holds an `&mut`, writes the payload in its `finally` while `y = &(*(*q).c).r` lives: code writing through what a payload holds writes no holder, so the holder loan of `q` stays live (decision 7821)
// The `loan-handle-field-rc-rc-*-own-field-finally-*` matrix rows the prototype rejected: the instance's frontier names `q`'s node whole, which a write of it would end every loan of, but a local's own place is written only through a loan made here or by assigning it.
//~ OUTCOME value 5
struct S: forget { r: &mut Int, x: Int }
struct S3: destruct { c: Rc[heap] S }
fn idr(r: &&mut Int) -> &&mut Int { r }
effect Pw { tail op poke() -> Unit; }
handler HF(mut h: &Rc[heap] S) for Pw { tail poke() { () } finally { (**self.h).x = 5; } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let q = rc[al](S3 { c: rc[al](S { r: &mut n, x: 0 }) });
    let y = idr(&(*(*q).c).r);
    with cw = HF(&(*q).c) { cw.poke() };
    let v = **y;
    let w = (*(*q).c).x;
    destroy q;
    v +% w
}
