// corpus.md §5.L.4 R-self-store-glue-mutex-helper ❌ R-Store: drop glue stores a borrow of its local into a `Mutex<&Int>` its field points to, through a helper
// `put(self.m, &y)` stores `&y` into `m`'s payload, which `main` reads after the glue ran. Drop glue has a `*self` like a clause, what its fields borrow, which outlives the glue (R-Store clause 6, decision 664); before, glue had none, so the call's write-back had nowhere to land. Borrow-liveness monitor.
//~ ERROR R-Store @6
//~ UNCHECKED violation borrow-liveness
fn put[Lock: Lock](m: &Mutex[&Int], x: &Int) -> Unit { Lock.with_lock(m, |c: &mut &Int| -> Unit { *c = x }) }
struct W: destruct { m: &Mutex[&Int] } drop[Lock: Lock] { let y = 5; put[Lock](self.m, &y) }
fn main[Lock: Lock]() -> Int {
    let zero = 0;
    let m = mutex<&Int>(&zero);
    { let w = W { m: &m }; destroy w; };
    Lock.with_lock(&m, |c: &mut &Int| -> Int { **c })
}
//| fn put(m: &Mutex<&Int>, x: &Int) with Lock { m.with_lock(|c| { *c = x }) }
//| struct W { m: &Mutex<&Int> } drop with Lock { let y = 5; put(self.m, &y) }
//| fn main() -> Int with Lock {
//|     let zero = 0;
//|     let m = mutex(&zero);
//|     { let w = W { m: &m }; };
//|     m.with_lock(|c| { **c })
//| }
