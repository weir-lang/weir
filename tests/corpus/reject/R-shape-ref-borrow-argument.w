// corpus.md §5.T R-shape-ref-borrow-argument ❌ R-ShapeStable, R-Spawn, W-Type
// A borrow into an enum taken through a `Ref[r]` cannot be passed on: the callee would take its parameter's referent for unique. The same aliasing is R-Spawn's since decision 309: `f` writes its region `r` and sees `o` as distinct from it, but the argument for `o` reaches the region `r` is instantiated at (R-Spawn clause 15).
//~ ERROR R-ShapeStable @18
//~ ERROR R-Spawn @18
//~ ERROR W-Type @18
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct Cell: forget copy { slot: Opt }
fn f<r: region>(o: &mut Opt, c: Ref[r] Cell) -> Int {
    match &mut *o {
        Full(p) => { c.slot = Empty; *p },
        Empty => 0,
    }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let c = alloc_ref(a, Cell { slot: Full(4) });
    f(&mut c.slot, c)
}
