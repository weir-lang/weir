// corpus.md §5.K.184 R-store-write-back-mutex-param ❌ R-Escape: a callee's `T` stored whole into a `Mutex[T]` payload behind an `&` argument is recorded, though the callee writes through no value of `T`
// Decision 1844 (hole of decision 1840): `put<T: copy>[l](m: &Mutex[T], x: T)` stores `x` into the payload through `with_lock`. Erasing the callee's `T` to `Unit` made `&Mutex[Unit]`, which holds no borrow, so `m` gained nothing from `&y` and the mutex read `y` after its block (borrow-liveness monitor). The callee writes through no value of `T`, but a payload of type `T` holds what it is handed.
//~ ERROR R-Escape @11
//~ UNCHECKED violation borrow-liveness
fn put<T: copy>[l: Lock](m: &Mutex[T], x: T) -> Unit {
    l.with_lock(m, |c: &mut T| -> Unit { *c = x })
}
fn main[l: Lock]() -> Int {
    let zero = 0;
    let m = mutex<&Int>(&zero);
    { let y = 5; put<&Int>[l](&m, &y) };
    l.with_lock(&m, |c: &mut &Int| -> Int { **c })
}
//| fn put<T: copy>(m: &Mutex<T>, x: T) with Lock { m.with_lock(|c| { *c = x }) }
//| fn main() -> Int with Lock {
//|     let zero = 0;
//|     let m = mutex(&zero);
//|     { let y = 5; put(&m, &y) };
//|     m.with_lock(|c| **c)
//| }
