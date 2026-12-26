// corpus.md §5.K.33 A-loan-lock-twice-payload-holds-mut ✅ a mutex whose payload holds an `&mut` is locked again and again through one `&`: that borrow holds back no write a lock makes in the payload
//~ OUTCOME value 7
struct S: forget { r: &mut Int }
fn main[l: Lock]() -> Int {
    let n = 0;
    let b = mutex(S { r: &mut n });
    let w = &b;
    l.with_lock(w, |s: &mut S| -> Unit { *s.r = 5 });
    let k = |h: &Mutex[S]| -> Unit { l.with_lock(h, |s: &mut S| -> Unit { *s.r = 6 }) };
    k(w);
    k(w);
    l.with_lock(w, |s: &mut S| -> Unit { *s.r = 7 });
    destroy b;
    n
}
