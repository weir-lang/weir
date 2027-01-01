// corpus.md §5.L.4 R-store-handler-mut-field-finally-shape ❌ R-Store, R-Loan: R-store-handler-field-finally-mutex with the handler holding `&mut Buf<W>`: the `finally`'s store reaches handler storage through an `&mut` field, which R-Store clause 2 refuses where it lands
// The exit check of what handler code leaves behind its fields judges only fields that reach a `Mutex` through `&` alone (decision 13031): through an `&mut` field the store is clause 2's, reported once, not again as a shape at the exit (a mutant dropping that filter adds R-ShapeStable here; Kernel W has `&mut` fields and is left as it was). Unchecked, `raw` fires at the read. The borrow stored goes through the `&mut` field it is stored behind: R-Loan clause 32 too (decision 16910).
//~ ERROR R-Loan @12
//~ ERROR R-Store @12
//~ UNCHECKED violation raw
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::index_ref_checked as buf_at};
struct W: destruct { i: Int, m: Mutex[Option<&W>] }
fn put_w[lk: Lock](a: &W, b: &W) -> Unit { lk.with_lock(&b.m, |p: &mut Option<&W>| -> Unit { *p = Some<&W>(a) }) }
effect Nop { tail op nop() -> Unit; }
handler Fin[lk: Lock, pa: Panic](xs: &mut Buf<W>[_]) for Nop {
    tail nop() { () }
    finally { put_w[lk](buf_at<W>[pa](&*self.xs, 0usize), buf_at<W>[pa](&*self.xs, 1usize)); }
}
fn main[al: Alloc, pa: Panic, lk: Lock]() -> Int {
    let xs: Buf<W>[_] = buf_new<W>[al]();
    buf_push<W>[al](&mut xs, W { i: 4, m: mutex<Option<&W>>(None<&W>()) });
    buf_push<W>[al](&mut xs, W { i: 5, m: mutex<Option<&W>>(None<&W>()) });
    with h = Fin[lk, pa](&mut xs) { () };
    let k = 0;
    loop { if k < 40 { buf_push<W>[al](&mut xs, W { i: k, m: mutex<Option<&W>>(None<&W>()) }); k = add[pa](k, 1); } else { break } };
    let b = buf_at<W>[pa](&xs, 1usize);
    let v = lk.with_lock(&(*b).m, |p: &mut Option<&W>| -> Int { match *p { Some(r) => r.i, None => 0 } });
    destroy xs;
    v
}
