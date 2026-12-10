// corpus.md §5.E R-rt-callback-suspend ❌ R-Residual: a closure passed to a `realtime` function suspends
// The closure performs a `once` op of a handler its caller installs: `Ys` is outside `realtime`.
//~ ERROR R-Residual @18
//~ UNCHECKED violation effect-row
// --- shared setup ---
effect Ys { once op park() -> Int; }
handler Q(mut q: Queue[Int, once]) for Ys {
    once park() cont k { push(self.q, k) }
    finally {
        let k = pop(self.q);
        resume k(7);
        drop_empty(self.q)
    }
}
fn render(acc: &mut Int, f: fn(Int) -> Int) -> Unit within realtime { *acc = f(*acc) }
fn main() -> Int {
    let a: Int = 1;
    with g = Q(queue()) { render(&mut a, |x: Int| -> Int { x +% g.park() }) };
    a
}
