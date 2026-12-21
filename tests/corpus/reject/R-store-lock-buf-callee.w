// corpus.md §5.L.4 R-store-lock-buf-callee ❌ R-Store, R-Escape: a callee storing through its `&Mutex` parameter is handed `&**q` of an `Rc` clone held in a `Buf` and a borrow of a block local; the original handle outlives the block
// A `Buf`'s elements lie in place in it, behind its raw pointer: the handle there is one the argument's storage holds, and the payload lies in its `Rc` cell (`write_back_owned`'s `cells`, R-Store clause 2; decision 14883). Unchecked, the read after the block fires.
//~ ERROR R-Store @20
//~ ERROR R-Escape @22
//~ ERROR R-Store @22
//~ UNCHECKED violation borrow-liveness
use std::buf::{Buf, Buf::new as buf_new, Buf::push as buf_push, Buf::first as buf_first};

fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let c: Rc[_] Mutex[Option<&Int>] = rc[Alloc](mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        let b: Buf<Rc[_] Mutex[Option<&Int>]>[_] = buf_new<Rc[_] Mutex[Option<&Int>]>[Alloc]();
        buf_push<Rc[_] Mutex[Option<&Int>]>[Alloc](&mut b, rc_clone(&c));
        match buf_first<Rc[_] Mutex[Option<&Int>]>(&b) {
            Some(q) => put[Lock](&**q, &x),
            None => (),
        };
        destroy b;
    };
    let _y = 9;
    let r = Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    });
    destroy c;
    r
}
