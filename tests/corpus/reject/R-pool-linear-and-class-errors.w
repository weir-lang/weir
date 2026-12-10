// corpus.md §5.D.1 R-pool-linear-and-class-errors ❌ R-GenCheck, R-IntLit, R-Kinds, R-Linear, R-RegionRef, W-Type
// `gen_new` requires a `Pool` owner and a non-`linear` element type (R-GenCheck); `alloc_ref` rejects a `Pool` owner (R-RegionRef); `*g` with no `Panic` capability is R-GenCheck (a node is used in place as `*[pa] g`, decision 639), and projecting `g.v` or borrowing `&g.v` on `Gen[p] T` is W-Type; `gen_set` propagates expected element type `T` to its replacement operand (R-IntLit); a generic `copy` struct requires `T: copy` (R-Kinds) and `discard` of a linear struct holding an abstract `T` is R-Linear.
//~ ERROR R-Kinds @17
//~ ERROR R-Linear @19
//~ ERROR R-IntLit @24
//~ ERROR W-Type @25
//~ ERROR R-GenCheck @31
//~ ERROR R-GenCheck @32
//~ ERROR R-RegionRef @33
//~ ERROR R-GenCheck @35
//~ ERROR W-Type @36
//~ UNCHECKED ill-formed
struct Tok: linear { v: Int }
fn consume(t: Tok) -> Unit { discard t }
struct Item: forget copy { v: Int }
enum OkEnumCopy<T: copy>: forget copy { OkV(T), NoV }
enum BadEnumCopy<T: copy>: forget copy { BadV(T, Arena) }
struct LinHold<T>: linear { x: T }
fn bad_discard<T>(l: LinHold<T>) -> Unit { discard l }
fn ok_discard<T: copy>(l: LinHold<T>) -> Unit { discard l }
fn set_lit_mismatch[al: Alloc, pn: Panic]() -> Unit {
    let p = pool[al]();
    let g = gen_new(p, 1u8);
    let _ = gen_set[pn](g, 300);
    let _ = gen_set[pn](123, 1u8);
    destroy p
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let p = pool[al]();
    let _bad_owner = gen_new(a, Item { v: 1 });
    let _bad_lin = gen_new(p, Tok { v: 2 });
    let _bad_ref = alloc_ref(p, Item { v: 3 });
    let g = gen_new(p, Item { v: 4 });
    let _d = *g;
    let _f = g.v;
    destroy p;
    0
}
