// corpus.md §5.D.1 R-region-write-op-param ❌ R-Spawn, W-Type
// An op taking `c: &Rc[_] P` whose clause writes the cell: `f` performs it on its capability parameter with `a`, and `main` hands `f` the clone `&r2` beside `&mut r1.n` into the same cell. The perform writes what `bump`'s parameter type names, region `_`, so `f` does (R-Spawn clauses 22 and 15, decision 666). Before, a capability parameter's performs charged nothing (`CapInfo::puts` is its state's) and the `with` dropped the clause's write of a region `B` binds no field of, so native code gave `m` `noalias`. Unchecked, the clause's write of `r1.n` between `f`'s write and read through `m` is the `noalias` monitor's (decision 7971; before it no monitor fired).
//~ ERROR R-Spawn @17
//~ ERROR W-Type @17
//~ UNCHECKED violation noalias
struct P: destruct { n: usize }
effect Bumper { tail op bump(c: &Rc[_] P) -> Unit; }
handler B for Bumper { tail bump(c: &Rc[_] P) { c.n = 100usize } }
fn f[b: Bumper](a: &Rc[_] P, m: &mut usize) -> usize {
    *m = 1usize;
    b.bump(a);
    *m
}
fn main[al: Alloc]() -> usize {
    let r1 = rc[al](P { n: 2usize });
    let r2 = rc_clone(&r1);
    let t = with h = B { f[h](&r2, &mut r1.n) };
    destroy r2;
    destroy r1;
    t
}
//| effect Bumper { fn bump(c: &Rc<P>) -> Unit; }
//| handler B for Bumper { fn bump(c: &Rc<P>) { c.n = 100usize } }
//| fn f(a: &Rc<P>, m: &mut usize) -> usize with Bumper { *m = 1usize; bump(a); *m }
