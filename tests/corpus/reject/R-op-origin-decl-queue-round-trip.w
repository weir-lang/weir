// corpus.md §5.D.1 R-op-origin-decl-queue-round-trip ❌ R-HandOut, W-Type
// A continuation whose answer declares `{x}` cannot enter a queue typed `Queue[&Int, once]`: the element type does not declare the origin, so the `push` is rejected, and the popped continuation would otherwise resume with `&self.n` unchecked (object-liveness monitor). A continuation taken from the state may be any suspending op's, so resuming one with `&self.n` hands `pick`'s perform a borrow of the state, which `-> &{x} Int` leaves out: R-HandOut at the clause (decision 647).
//~ ERROR R-HandOut @8
//~ ERROR W-Type @8
//~ UNCHECKED violation object-liveness
effect Pick { once op pick(x: &Int) -> &{x} Int; }
handler H(n: Int, mut q: Queue[&Int, once]) for Pick {
    once pick(x: &Int) cont k { push(self.q, k); let k2 = pop(self.q); resume k2(&self.n) }
    finally { drop_empty(self.q) }
}
fn main() -> Int { let v = 5; let r = with h = H(9, queue()) { h.pick(&v) }; *r }
