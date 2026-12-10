// corpus.md §5.J A-envelope-let-call-arg-helper-quiet ✅ R-Envelope: R-envelope-let-call-arg-helper's neighbour: the arena's backing's clauses perform through a handler whose clause runs nothing (decision 7270)
// The call's run allocates through `a` in the callee and charges its backing `h`'s clause row, `l`'s `{}` with the root `Alloc`'s, within `soft`: nothing it adds is excluded. Rewritten over a region owner from the budget case of the same name. Value 1.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { () } }
handler Bk[up: Alloc, l: Lg] for Alloc region up {
    tail alloc(m: Layout) { l.lg(1); up.alloc(m) }
    tail free(m: Mem[_]) { l.lg(2); up.free(m) }
    tail resize(m: &mut Mem[_], z: Layout) { up.resize(m, z) }
}
struct S: forget { v: Int }
limit soft = names only {Alloc, Free, Lg, Lock} ground {heap, block, halt};
fn rh(y: &mut Arena[_]) -> Unit { let q = alloc_ref(*y, S { v: 1 }); () }
fn main[al: Alloc]() -> Int {
    with l = LgF {
        with h = Bk[al, l] {
            let a = arena[h]();
            let g: fn(&mut Arena[a]) -> Unit within soft = |x: &mut Arena[a]| -> Unit { rh(x) };
            g(&mut a);
            destroy a;
            1
        }
    }
}
