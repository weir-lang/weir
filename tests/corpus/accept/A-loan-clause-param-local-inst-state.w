// corpus.md §5.O.4 A-loan-clause-param-local-inst-state ✅ R-loan-clause-param-callback-inst-state's neighbour: the clause holds a borrow of an instance it installs itself across a call of its `fn` parameter
// Decision 3180 (mutation pass): the perform's closure cannot reach `y`, which the clause installed, so only a loan of a capability from outside the clause meets the call (R-Envelope clause 11). Value 1.
//~ OUTCOME value 1
effect Peek { tail op peek() -> &Int; tail op bump() -> Unit; }
handler P(n: Int, mut b: Int) for Peek { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect Run { tail op run(f: fn() -> Unit) -> Int; }
handler X for Run { tail run(f: fn() -> Unit) { with y = P(1, 0) { let q = y.peek(); f(); *q } } }
fn main() -> Int {
    with p = P(1, 0) { with x = X { x.run(|| -> Unit { p.bump() }) } }
}
