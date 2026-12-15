// corpus.md §5.L.4 A-store-lock-rc-plain-payload ✅ value 11: a `Rc<Mutex<Int>>` clone locked by its own code and by a callee handed `&*h` and a borrow of a block local: a payload that holds no borrow keeps its use
// Nothing a borrow could be kept in lies in the cell, so no store lands there (decision 14881).
//~ OUTCOME value 11
fn bump[Lock: Lock](m: &Mutex[Int], v: &Int) -> Unit {
    Lock.with_lock(m, |o: &mut Int| -> Unit {
        *o = *o +% *v;
    });
}

fn main[Alloc: Alloc, Lock: Lock]() -> Int {
    let c: Rc[_] Mutex[Int] = rc[Alloc](mutex<Int>(1));
    {
        let x = 5;
        let h = rc_clone(&c);
        bump[Lock](&*h, &x);
        Lock.with_lock(&*h, |o: &mut Int| -> Unit {
            *o = *o +% x;
        });
        destroy h;
    };
    let __t1 = Lock.with_lock(&*c, |o: &mut Int| -> Int { *o });
    destroy c;
    __t1
}
