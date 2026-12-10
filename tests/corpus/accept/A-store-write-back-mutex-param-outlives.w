// corpus.md §5.K.184 A-store-write-back-mutex-param-outlives ✅ R-Store: the neighbour of R-store-write-back-mutex-param, a callee's `T` stored into a `Mutex[T]` payload borrowing what outlives the mutex
// Decision 1844: `m` gains `&y` through `put`'s `with_lock`, and `y` is declared before `m`, so the payload's borrow is live wherever `m` is read. The by-value `x: T` still gains nothing (decision 1840). Value 5.
//~ OUTCOME value 5
fn put<T: copy>[l: Lock](m: &Mutex[T], x: T) -> Unit {
    l.with_lock(m, |c: &mut T| -> Unit { *c = x })
}
fn main[l: Lock]() -> Int {
    let zero = 0;
    let y = 5;
    let m = mutex<&Int>(&zero);
    put<&Int>[l](&m, &y);
    l.with_lock(&m, |c: &mut &Int| -> Int { **c })
}
//| fn put<T: copy>(m: &Mutex<T>, x: T) with Lock { m.with_lock(|c| { *c = x }) }
//| fn main() -> Int with Lock {
//|     let zero = 0;
//|     let y = 5;
//|     let m = mutex(&zero);
//|     put(&m, &y);
//|     m.with_lock(|c| **c)
//| }
