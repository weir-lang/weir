// corpus.md §5.K.208 R-store-through-an-arc-read-out-of-an-array ❌ R-Store, R-Escape: `put` stores `&x` in the mutex of an `Arc` reached by a borrow read out of an array of borrows, and `x` ends before the mutex does
// Found by breaking the self-hosted check: with a mutant of `Walk::runs` (beside.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Store @13
//~ ERROR R-Escape @25
//~ ERROR R-Store @25
//~ UNCHECKED violation borrow-liveness
effect Put {
    tail op put(x: &mut &Arc[_] Mutex[Option<&Int>], v: keep &Int) -> Unit;
}
handler Into[Lock: Lock] for Put {
    tail put(x: &mut &Arc[_] Mutex[Option<&Int>], v: &Int) {
        let c = *x;
        Lock.with_lock(&**c, |o: &mut Option<&Int>| -> Unit {
            *o = Some<&Int>(v);
        });
    }
}
fn g[Put: Put, Lock: Lock, Alloc: Alloc]() -> Int {
    let c: Arc[_] Mutex[Option<&Int>] = arc[Alloc](mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        let a: Array[1] &Arc[_] Mutex[Option<&Int>] = [&c];
        let ra = &a;
        let h = array_get(ra, 0usize);
        Put.put(&mut h, &x);
    };
    let _y = 9;
    let __t1 = Lock.with_lock(&*c, |o: &mut Option<&Int>| -> Int {
        match *o {
            Some(r) => *r,
            None => 0,
        }
    });
    destroy c;
    __t1
}
fn main[Lock: Lock, Alloc: Alloc]() -> Int { with __h1 = Into[Lock] { g[__h1, Lock, Alloc]() } }
