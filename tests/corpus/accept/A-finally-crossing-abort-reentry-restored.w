// corpus.md §5.L.5 A-finally-crossing-abort-reentry-restored ✅ R-finally-crossing-abort-reentry-moved's neighbour: the `raise` path puts `self.x` back before it throws, so the `finally` of `Fin[c]` that the abort runs re-enters a clause whose field is there (decision 3751)
//~ OUTCOME value 3
enum E: forget { A(Int), B }
effect Act { tail op peek() -> Int; }
effect Op2 { tail op nop() -> Unit; }
handler Catch for Throw { raise throw(m: Str) { event("caught") } }
handler Fin[c: Act] for Op2 {
    tail nop() { () }
    finally { c.peek(); () }
}
handler H(mut x: E) for Act {
    tail peek() { match &self.x { A(n) => *n, B => 0 } }
    finally[c] {
        with t = Catch {
            with g = Fin[c] {
                let y = self.x;
                if coin() { self.x = y; t.throw("out") } else { self.x = y; () }
            }
        }
    }
}
fn main() -> Int {
    with h = H(A(3)) { h.peek() }
}
