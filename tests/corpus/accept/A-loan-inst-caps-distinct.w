// corpus.md §5.K.15 A-loan-inst-caps-distinct ✅ As R-loan-inst-caps-alias with distinct instances, through `go[h, k]` and directly as `Z[k, h]`

// each Δ_inst instance's state is its own node, so a loan of one is not met by entering the other. Value 3. As R-loan-inst-caps-alias with distinct instances, installed directly (`Z[k, h]`) and through `go[h, k]`: each `[caps]` capability's state is its own node.
//~ OUTCOME value 3
effect Rd { tail op peek() -> &Int; tail op bump() -> Unit; }
handler H(n: Int, mut b: Int) for Rd { tail peek() { &self.n } tail bump() { self.b = self.b +% 1 } }
effect U { tail op u() -> Int; }
handler Z[e: Rd, f: Rd] for U { tail u() { let p = e.peek(); f.bump(); *p } }
fn go[e: Rd, f: Rd]() -> Int { with z = Z[e, f] { z.u() } }
fn main() -> Int { with h = H(1, 0) { with k = H(2, 0) { go[h, k]() +% { with z = Z[k, h] { z.u() } } } } }
