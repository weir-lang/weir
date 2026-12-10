// corpus.md §5.J A-envelope-let-call-handed-bounded ✅ R-BoundSupply: R-envelope-let-call-handed-owner's neighbour: the function runs within `soft` and the closure's envelope `soft + edges {A}`; the arena's backing runs nothing but the root's (decision 7270)
// Rewritten over an owner from the budget case of this name. The stand-in for the handed arena's backing that the call's run uses is admitted: `app` is limited within the envelope's names and ground, so its callers hold what it was handed (R-BoundSupply clause 4). The envelope's edges `{A}` do not narrow that test: they are R-Envelope's, and the carriers a run is handed have clause rows, not edges.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn app(v: &mut Arena) -> Unit within soft {
    let g: fn(&mut Arena[v]) -> Unit within soft + edges {A} = |x: &mut Arena[v]| -> Unit { let q = alloc_ref(*x, Q { x: 1 }); () };
    g(v)
}
fn main[al: Alloc]() -> Int { with bk = Bk[al] { let a = arena[bk](); app(&mut a); 1 } }
