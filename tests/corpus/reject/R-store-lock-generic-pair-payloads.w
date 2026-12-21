// corpus.md §5.L.4 R-store-lock-generic-pair-payloads ❌ R-Store: generic code's `Rc` cell holds two `Mutex`es, of `Option<T>` and `Option<U>`; a callee locking the first is handed a borrow of a local of type `T`
// Each `Mutex` the cell holds in place is a place the callee may store into, both under one handle: the one of `Option<T>` keeps the borrow of `T`, whichever field is walked first (`write_back_owned`'s `cells` and `takes`, R-Store clause 2).
//~ ERROR R-Store @11
struct Two<A, B>: forget { a: A, b: B }
fn put<T: copy>[Lock: Lock](m: &Mutex[Option<T>], r: &T) -> Unit {
    Lock.with_lock(m, |o: &mut Option<T>| -> Unit { let old = replace(o, Some<T>(*r)); destroy old; });
}
fn via<T: copy, U: forget>[al: Alloc, Lock: Lock](v: T) -> T {
    let c: Rc[_] Two<Mutex[Option<T>], Mutex[Option<U>]> = rc[al](Two<Mutex[Option<T>], Mutex[Option<U>]> { a: mutex<Option<T>>(None<T>()), b: mutex<Option<U>>(None<U>()) });
    let x = v;
    put<T>[Lock](&(*c).a, &x);
    destroy c;
    v
}
fn main[al: Alloc, Lock: Lock]() -> Int { via<Int, Int>[al, Lock](7) }
