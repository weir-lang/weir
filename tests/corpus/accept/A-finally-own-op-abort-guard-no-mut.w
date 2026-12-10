// corpus.md §5.K.80 A-finally-own-op-abort-guard-no-mut ✅ R-ShapeStable: R-finally-own-op-abort-guard-shape's neighbour: the handler declares no `mut` field, so its clauses write nothing of `self` and the guard's `*p` reads a live payload
// The own instance's entry at the call retires `self`'s variants only when its clauses may write a field (R-SharedState clause 2, decision 844). Value `()`.
//~ OUTCOME value ()
enum Opt: forget copy { Full(Int), Empty }
effect E { tail op peek() -> Int; }
effect T { raise op throw() -> Unit; }
handler Catch for T { raise throw() { () } }
fn f[c: E, t: T]() -> Unit { let n = c.peek(); t.throw() }
handler H(e: Opt) for E shared {
    tail peek() { 0 }
    finally[c] {
        with t = Catch {
            match &self.e {
                Full(p) => {
                    f[c, t]() on_abort { let v = *p; () };
                    ()
                },
                Empty => ()
            }
        }
    }
}
fn main() -> Unit { with h = H(Full(4)) { () } }
