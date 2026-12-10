// corpus.md §5.V R-generic-resume-local ❌ R-HandOut
// A generic `resume k(v: T)` checks `handed_value` on `v`'s origins even when `T` is abstract, rejecting a clause local borrow `&x` handed to a continuation whose body outlives the clause (R-HandOut; cont-capture monitor).
//~ ERROR R-HandOut @7
//~ UNCHECKED violation cont-capture
effect P<T> { once op get() -> T; once op park() -> Unit; }
handler H[al: Alloc](mut q: Queue[Unit, once]) for P<&Int> {
    once get() cont k { let x = 5; resume k(&x); 0 }
    once park() cont k { push(self.q, k); 0 }
    finally { let k = pop(self.q); resume k(()); drop_empty(self.q) }
}
fn main[al: Alloc]() -> Int {
    with h = H[al](queue()) { let r = h.get(); h.park(); *r }
}
