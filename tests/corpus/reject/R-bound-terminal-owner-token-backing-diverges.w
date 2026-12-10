// corpus.md §5.O.1 R-bound-terminal-owner-token-backing-diverges ❌ R-Bound: A-terminal-owner-token-backing with the arena over an `Alloc` whose `alloc` clause loops
// Decision 6090. The arena's refill runs `Spin`'s `alloc`, whose row holds `diverge`, outside the `terminates` inferred for `H`'s `ba` from the token's use. Unchecked, the run exhausts its fuel.
//~ ERROR R-Bound @11
//~ UNCHECKED inconclusive fuel
struct S: forget { v: Int }
effect K { terminal op die() -> !; }
handler H[df: Fatal, ba: Alloc] for K {
    terminal die() { let x = arena[ba](); let b: Box[x] S = with x { new[x.alloc] S { v: 1 } }; destroy b; df.fatal("x") }
}
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { loop {} } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
fn main[f: Fatal, al: Alloc]() -> Unit { with s = Spin[al] { with k = H[f, s] { k.die() } } }
