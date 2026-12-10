// corpus.md §5.D.1 R-region-write-op-callback-param ❌ R-Spawn, W-Type
// An op taking `mk: fn() -> Self_`, at `Ref[_] P` a callback returning a handle into region `_`: its canonical clause writes through `mk()`, which its parameter type names, so `B` is within the trait bound (R-Canon clause 3), and the perform in `f` writes region `r`. `main` hands `f` `x` beside `&mut x.n` into the same region: R-Spawn (clauses 13 and 15, decision 675). Before, `handle_storage` saw no handle behind a callback type, and R-Canon rejected `B`. Unchecked, the clause writes `x.n` during `f`'s activation, whose `m` native code marks `noalias`: the `noalias` monitor (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @18
//~ ERROR W-Type @18
//~ UNCHECKED violation noalias
effect Bump<Self_> { tail op bump(mk: fn() -> Self_) -> Unit; }
struct P: destruct { n: Int }
handler B for Bump<Ref[_] P> { tail bump(mk: fn() -> Ref[_] P) { let q = mk(); q.n = 100 } }
canon Bump<Ref[_] P> = B;
fn f<r: region>(a: Ref[r] P, m: &mut Int) -> Int {
    *m = 1;
    with h = canon Bump<Ref[r] P> { h.bump(|| -> Ref[r] P { a }) };
    *m
}
fn main[al: Alloc]() -> Int {
    let ar = arena[al]();
    let x = alloc_ref(ar, P { n: 2 });
    f(x, &mut x.n)
}
