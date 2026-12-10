// corpus.md §5.S.5 R-owned-cell-shared-state-lend-int ❌ R-SharedState: a `shared` clause lends `&mut` of an `Int` state field to a callee; the `mut` field is a cell no `shared` clause borrows (Kernel W fragment)
// Was the accept case A-owned-cell-shared-state-lend-int (value 1), the neighbour of R-owned-cell-shared-state-lend: the lent place owns no storage, so W-Type clause 21 lets it be (decision 7750). Since R-SharedState clause 8 (design decision 87; decisions 8061, 8063) every borrow of a `shared` receiver's `mut` field in a clause is refused, whatever its type owns: `touch` gets `self.k` by copy (`touch(&mut c)` of `let c = self.k`) and the clause writes back by assignment. A type rule, as W-Type's are: the unchecked run reads 1 with no monitor firing (no UNCHECKED line).
//~ ERROR R-SharedState @6
fn touch(b: &mut Int) -> Int { *b }
effect E { tail op poke() -> Int; }
handler H(mut k: Int) for E shared { tail poke() { touch(&mut self.k) } }
fn main() -> Int { with h = H(1) { h.poke() } }
