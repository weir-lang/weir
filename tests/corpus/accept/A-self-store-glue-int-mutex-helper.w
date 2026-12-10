// corpus.md §5.L.4 A-self-store-glue-int-mutex-helper ✅ R-self-store-glue-mutex-helper's neighbour: the glue's helper copies its local's value into a `Mutex<Int>`
// `put(self.m, &y)` may store into what `self.m` points to, typed `Mutex<Int>` at the call, which holds no borrow (R-Store clause 5, decision 664). Value 5.
//~ OUTCOME value 5
fn put[Lock: Lock](m: &Mutex[Int], x: &Int) -> Unit { Lock.with_lock(m, |c: &mut Int| -> Unit { *c = *x }) }
struct W: destruct { m: &Mutex[Int] } drop[Lock: Lock] { let y = 5; put[Lock](self.m, &y) }
fn main[Lock: Lock]() -> Int {
    let m = mutex<Int>(0);
    { let w = W { m: &m }; destroy w; };
    Lock.with_lock(&m, |c: &mut Int| -> Int { *c })
}
//| fn put(m: &Mutex<Int>, x: &Int) with Lock { m.with_lock(|c| { *c = *x }) }
//| struct W { m: &Mutex<Int> } drop with Lock { let y = 5; put(self.m, &y) }
//| fn main() -> Int with Lock {
//|     let m = mutex(0);
//|     { let w = W { m: &m }; };
//|     m.with_lock(|c| { *c })
//| }
