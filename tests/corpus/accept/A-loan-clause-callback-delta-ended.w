// corpus.md §5.K.155 A-loan-clause-callback-delta-ended ✅ R-loan-clause-callback-delta's neighbour: the borrow ends before the call, or `p` is a `shared` instance
// Decision 2965. `KEnded` reads `*q` before calling `f`; `K` runs over the `shared` `S` (value 4).
//~ OUTCOME value 4
effect Peek { tail op peek() -> &Int; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } }
handler S(n: Int) for Peek shared { tail peek() { &self.n } }
effect Run { tail op run(f: fn() -> Int) -> Int; }
handler K[p: Peek] for Run { tail run(f: fn() -> Int) { let q = p.peek(); let z = f(); *q +% z } }
handler KEnded[p: Peek] for Run { tail run(f: fn() -> Int) { let q = p.peek(); let n = *q; let z = f(); n +% z } }
fn main() -> Int {
    let n1 = with p = P(1, 0) { with k = KEnded[p] { k.run(|| -> Int { let w = p.peek(); *w }) } };
    let n2 = with s = S(1) { with k = K[s] { k.run(|| -> Int { let w = s.peek(); *w }) } };
    n1 +% n2
}
