// corpus.md §5.L.5 A-guard-reenters-other-self-field ✅ R-guard-reenters-moved-self-field's neighbour: the re-entered clause reads `self.k`, not the moved `self.n` (decision 329)
//~ OUTCOME value 3
struct N: forget { x: Int }
effect Get { tail op get() -> Int; }
handler H(n: N, k: N) for Get {
    tail get() { self.k.x }
    finally[c] {
        with io = LocalExecutor {
            { let m = self.n; io.readable(); () } on_abort { let w = c.get(); () };
            ()
        }
    }
}
fn main() -> Int { with c = H(N { x: 3 }, N { x: 3 }) { c.get() } }
