// corpus.md §5.L.5 A-guard-names-self-field-moved-after ✅ R-guard-names-moved-self-field's neighbour: `self.n` is moved after the last abort point, so every abort that runs the guard finds it owned (decision 329)
//~ OUTCOME value 3
struct N: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H(n: N) for Get {
    tail get() { self.n.x }
    finally[c] {
        with io = LocalExecutor {
            { io.readable(); let m = self.n; () } on_abort { let w = self.n.x; () };
            ()
        }
    }
}
fn main() -> Int { with c = H(N { x: 3 }) { c.get() } }
