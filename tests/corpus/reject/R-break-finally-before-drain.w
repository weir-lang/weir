// corpus.md §5.U R-break-finally-before-drain ❌ R-Linear
//~ ERROR R-Linear @9
//~ UNCHECKED violation resume

// `finally` breaks out of its drain loop before `pop(self.q)` and `drop_empty(self.q)` run: `self.q` is left unconsumed in handler state (R-Linear, unchecked resume monitor).
effect Park { once op park() -> Unit; }
handler H(mut q: Queue[Unit, once]) for Park {
    once park() cont k { push(self.q, k) }
    finally {
        loop {
            if true {
                break
            } else {
                let k = pop(self.q);
                resume k(())
            }
        }
    }
}
fn main() -> Int {
    with p = H(queue()) { p.park() };
    0
}
