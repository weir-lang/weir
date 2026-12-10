// corpus.md §5.J R-bound-carried-owner-borrow-field ❌ R-BoundSupply: a struct holding `&mut Option<Arena>` is handed by value to a function within `soft`, which takes the arena out through the field, allocates through it and destroys it (decision 7280)
// As R-bound-carried-owner-two-borrows, through a borrow field of a by-value parameter: the struct borrows an owner (R-Owner clause 8), which `Shape::handed` counts. Unchecked, `effect-row` fires inside `app`.
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
struct Hd: forget { p: &mut Option<Arena> }
fn app(h: Hd) -> Unit within soft { match replace(&mut *h.p, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let v = Some<Arena>(a);
        app(Hd { p: &mut v });
        destroy v;
        1
    }
}
