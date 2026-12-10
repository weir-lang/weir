// corpus.md §5.O.1 A-terminal-owner-token-backing ✅ R-Conform: a `terminal` clause allocates through an arena over a Δ_inst `Alloc`; the token's divergence is its backing's, so the backing is inferred `terminates`, as for a direct `new[ba]`
// Decision 6090. `x.alloc`'s clause row holds its backing's atom and row (R-BoundSupply clause 3, decision 5860); its `diverge` is blamed on `ba`, as a handler instance's is on its Δ_inst, so inference bounds `ba: Alloc terminates` (R-Bound) and the root `Alloc` supplied in `main` meets it. Before, the cause was the token's own and the clause was R-Conform.
//~ OUTCOME halt "x"
//~ TRACE fatal:x
struct S: forget { v: Int }
effect K { terminal op die() -> !; }
handler H[df: Fatal, ba: Alloc] for K {
    terminal die() { let x = arena[ba](); let b: Box[x] S = with x { new[x.alloc] S { v: 1 } }; destroy b; df.fatal("x") }
}
fn main[f: Fatal, al: Alloc]() -> Unit { with k = H[f, al] { k.die() } }
