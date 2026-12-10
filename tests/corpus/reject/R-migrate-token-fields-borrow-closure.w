// corpus.md §5.O.5 R-migrate-token-fields-borrow-closure ❌ R-Migrate: its vehicle suspends on a `WorkStealing` that `main` installs (decision 13640).
// R-migrate-token-fields-borrow with the suspension in a closure written before the `with` and called by name inside it: the body runs at `mzf1()`, where `g` is out of its literal's view, so the suspension state does not hold it; `G`'s token is portable by its signature, so it was not left behind either, and `g.x()` read the non-portable `a` on the thread the task moved to. A token left behind is judged as a held one is, with what its instance's fields borrow (decision 842; found by the mutation gate, `WEIR_MUT_SEED=1` mutant 133527, `stmt-closure > stmt-copy > stmt-swap` on R-migrate-token-fields-borrow). Neighbours: A-migrate-token-fields-borrow-closure-portable, R-migrate-token-fields-borrow-shadowed. Migration monitor.
//~ ERROR R-Migrate @10
//~ UNCHECKED violation migration
struct A: forget affine { v: Int }
effect X { tail op x() -> Int; }
handler G(r: &Int) for X shared { tail x() { *self.r } }
fn main() -> Int { with mv = WorkStealing {
    let a = A { v: 1 };
    let mzf1 = || -> Unit { shield { mv.readable() }; };
    with g = G(&a.v) {
        mzf1();
        g.x()
    }
} }
