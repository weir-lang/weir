// corpus.md §5.L.4 A-store-lock-generic-owned-arg ✅ value 7: generic code hands a callee locking a `Mutex[Two<T, Option<U>>]` in its own `Rc` cell a borrow of a local of its `owned` type parameter `T`
// A store into the payload keeps only what an argument whose type names a type parameter the payload opens hands: `U` is open, but `T` is `owned` and the borrow `&T` names only `T`, so no borrow lands in the cell (`write_back_owned`'s `takes`, R-Store clause 2).
//~ OUTCOME value 7
struct Two<A, B>: forget { a: A, b: B }
fn put<T: copy owned, U: forget>[Lock: Lock](m: &Mutex[Two<T, Option<U>>], r: &T) -> Unit {
    Lock.with_lock(m, |o: &mut Two<T, Option<U>>| -> Unit { o.a = *r; });
}
fn via<T: copy owned, U: forget>[al: Alloc, Lock: Lock](v: T) -> T {
    let c: Rc[_] Mutex[Two<T, Option<U>>] = rc[al](mutex<Two<T, Option<U>>>(Two<T, Option<U>> { a: v, b: None<U>() }));
    let x = v;
    put<T, U>[Lock](&*c, &x);
    let y = Lock.with_lock(&*c, |o: &mut Two<T, Option<U>>| -> T { o.a });
    destroy c;
    y
}
fn main[al: Alloc, Lock: Lock]() -> Int { via<Int, Int>[al, Lock](7) }
