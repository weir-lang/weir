// corpus.md §5.D.1 R-region-write-trait-homed-ref ❌ R-Spawn, W-Type
// A homed `S[r]` holds a `Ref[r] P`, and the trait impl writes the target: `f`'s perform writes region `r` (`&S[r]` names it through `home`), which `main` instantiates at the arena `&mut x.n` points into (R-Spawn clauses 22 and 15, decision 666). Unchecked, the impl's write of `x.n` during `f`'s activation is the `noalias` monitor's (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @20
//~ ERROR W-Type @20
//~ UNCHECKED violation noalias
effect Bump<Self_> { tail op bump(__self: &Self_) -> Unit; }
struct P: destruct { n: Int }
struct S: forget copy { r: Ref[home] P }
handler Bump__S for Bump<S[_]> { tail bump(__self: &S[_]) { __self.r.n = 100 } }
canon Bump<S[_]> = Bump__S;
fn f<r: region>(a: &S[r], m: &mut Int) -> Int {
    *m = 1;
    with h = canon Bump<S[r]> { h.bump(a) };
    *m
}
fn main[al: Alloc]() -> Int {
    let ar = arena[al]();
    let x = alloc_ref(ar, P { n: 2 });
    let s: S[ar] = S { r: x };
    f(&s, &mut x.n)
}
//| struct S: copy { r: Ref<P> in home }
//| impl Bump for S { fn bump(&self) { self.r.n = 100 } }
//| fn f<r>(a: &S in r, m: &mut Int) -> Int { *m = 1; a.bump(); *m }
