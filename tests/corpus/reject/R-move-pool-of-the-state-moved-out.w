// corpus.md §5.K.207 R-move-pool-of-the-state-moved-out ❌ W-Move: `gen_new` takes a node of a pool that the `finally` moved out of its state
// Found by the fuzzer, beside the self-hosted check: an owner that moved was left to R-Owner, which judges a local.
//~ ERROR W-Move @8
//~ UNCHECKED violation object-liveness
effect E { tail op e() -> Unit; }
handler H(nodes: Pool) for E {
    tail e() { let g = gen_new(self.nodes, 5); () }
    finally { let n = self.nodes; let g = gen_new(self.nodes, 5); destroy n }
}
fn main[al: Alloc]() -> Unit { with h = H(pool[al]()) { h.e() } }
