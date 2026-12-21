// corpus.md §5.K R-store-lock-generic-rc-beside-ref ❌ R-Store: generic code's local holds an `Rc` cell and a `Ref` handle, each with a `Mutex[Option<T>]` in place; a callee locking the cell's is handed a borrow of a local of type `T`
// (killed `replace == with != in Checker<'p>::cells_walk`, a walk now `holder_positions`) Two handles over payloads of one type are two places the callee may store into (`write_back_owned`'s `cells` keeps a pair per handle): the `Ref`'s arena ends before `x`, so only the `Rc` cell is refused. With `!=` the walk drops the cell's pair as a repeat of the `Ref`'s and accepts. Static only.
//~ ERROR R-Store @12
struct Two<A, B>: forget { a: A, b: B }
fn put<T: copy>[Lock: Lock](m: &Mutex[Option<T>], r: &T) -> Unit {
    Lock.with_lock(m, |o: &mut Option<T>| -> Unit { let old = replace(o, Some<T>(*r)); destroy old; });
}
fn via<T: copy>[al: Alloc, Lock: Lock](v: T) -> T {
    let x = v;
    let t = arena[al]();
    let w = Two<Rc[_] Mutex[Option<T>], Ref[t] Mutex[Option<T>]> { a: rc[al](mutex<Option<T>>(None<T>())), b: alloc_ref(t, mutex<Option<T>>(None<T>())) };
    put<T>[Lock](&*w.a, &x);
    destroy w;
    destroy t;
    v
}
fn main[al: Alloc, Lock: Lock]() -> Int { via<Int>[al, Lock](7) }
