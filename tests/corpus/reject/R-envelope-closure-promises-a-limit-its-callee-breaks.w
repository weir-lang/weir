// corpus.md §5.K.208 R-envelope-closure-promises-a-limit-its-callee-breaks ❌ R-Envelope, R-BoundSupply: `g`'s type promises `within soft`, and its body grows the arena that it is handed; calling it is a fault too (R-BoundSupply)
// Found by breaking the self-hosted check: with a mutant of `given_leaves` (limit.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Envelope @16
//~ ERROR R-BoundSupply @17
//~ UNCHECKED violation effect-row
handler Bk[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
limit soft = names only {};
fn rh(y: &mut Arena) -> Unit { let q = alloc_ref(*y, 0); }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { rh(x) };
        g(&mut a);
        0
    }
}
