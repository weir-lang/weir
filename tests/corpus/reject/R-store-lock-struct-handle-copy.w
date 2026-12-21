// corpus.md §5.L.4 R-store-lock-struct-handle-copy ❌ R-Store, R-Escape: `mx = &*h.r` copies the `&Mutex` of an `Rc` clone held in a struct, and the program's own `with_lock` on it stores a borrow of a block local; the original handle outlives the block
// The holder `h` holds the handle in place with a `Mutex` of the argument's type in its payload, so the store lands in the `Rc` cell (`write_back_owned`'s `cells`, R-Store clause 3; decision 14887). Unchecked, the read after the block fires.
//~ ERROR R-Escape @19
//~ ERROR R-Store @19
//~ UNCHECKED violation borrow-liveness
struct S: destruct { k: Int, r: Rc[heap] Mutex[Option<&Int>], j: Int }
fn put[Lock: Lock](m: &Mutex[Option<&Int>], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Option<&Int>| -> Unit {
        *o = Some<&Int>(v);
    });
}

fn main[Alloc: Alloc, Free: Free, Lock: Lock]() -> Int {
    let c: Rc[heap] Mutex[Option<&Int>] = rc[Alloc](mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        let h = S { k: 1, r: rc_clone(&c), j: 2 };
        let mx = &*h.r;
        Lock.with_lock(mx, |o: &mut Option<&Int>| -> Unit {
            *o = Some<&Int>(&x);
        });
        destroy h;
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
