// corpus.md §5.W.17 R-canon-bound-writes-row-handle ❌ R-Canon, W-Type
// `BumpInt`'s clause writes the node a handle from its row op `s.get()` reaches, which no parameter of `bump` names: an installation's perform is told only of the writes the op's parameter types name (R-Spawn clause 22), so `f` would write `_` unseen and native code would give `m` `noalias` while the clause writes `x.n`. A canonical clause writes no region storage its op's parameter types do not name (R-Canon clause 3, decision 666); the same clause in a non-canonical handler is charged at its `with` (R-Spawn). Unchecked, the clause's write of `x.n` during `f`'s activation is the `noalias` monitor's (decision 7971; before it no monitor fired).
// --- shared setup ---
struct P: forget { n: Int }
effect Src { tail op get() -> Ref[_] P; }
effect Bump<Self_> { tail op bump(x: &Self_) -> Unit row { Src }; }
handler BumpInt[s: Src] for Bump<Int> { tail bump(x: &Int) { let r = s.get(); r.n = 100 } }
handler Give(r: Ref[_] P) for Src { tail get() { self.r } }
// --- case ---
//~ ERROR R-Canon @13
//~ ERROR W-Type @18
//~ UNCHECKED violation noalias
canon Bump<Int> = BumpInt;
fn f[s: Src](m: &mut Int) -> Int { *m = 1; let z = 0; with h = canon Bump<Int>[s] { h.bump(&z) }; *m }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let x = alloc_ref(a, P { n: 2 });
    with s = Give(x) { f[s](&mut x.n) }
}
