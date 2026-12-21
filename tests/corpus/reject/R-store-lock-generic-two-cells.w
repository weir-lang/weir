// corpus.md §5.L.4 R-store-lock-generic-two-cells ❌ R-Store: generic code's local holds two `Rc` cells, each with a `Mutex[Option<T>]` in place; a callee locking one is handed a borrow of a local of type `T`
// What the callee may store into either cell is a borrow only inside a `T` value, so declaring `T: owned` would keep both cells borrow-free: the report suggests it (`write_back_owned`'s `cells`, R-Store clause 2).
//~ ERROR R-Store @11
struct Two<A, B>: destruct { a: A, b: B }
fn put<T: copy>[Lock: Lock](m: &Mutex[Option<T>], r: &T) -> Unit {
    Lock.with_lock(m, |o: &mut Option<T>| -> Unit { let old = replace(o, Some<T>(*r)); destroy old; });
}
fn via<T: copy>[al: Alloc, Lock: Lock](v: T) -> T {
    let w = Two<Rc[_] Mutex[Option<T>], Rc[_] Two<Int, Mutex[Option<T>]>> { a: rc[al](mutex<Option<T>>(None<T>())), b: rc[al](Two<Int, Mutex[Option<T>]> { a: 1, b: mutex<Option<T>>(None<T>()) }) };
    let x = v;
    put<T>[Lock](&*w.a, &x);
    destroy w;
    v
}
fn main[al: Alloc, Lock: Lock]() -> Int { via<Int>[al, Lock](7) }
