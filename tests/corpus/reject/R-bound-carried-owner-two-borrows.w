// corpus.md §5.J R-bound-carried-owner-two-borrows ❌ R-BoundSupply: an `Option<Arena>` over a user backing whose clauses call a row-less extern is handed as `&mut &mut` to a function within `soft`, which takes the arena out, allocates through it and destroys it (decision 7280)
// R-Owner clause 8's predicate (`hands_instance`) looked through one borrow, so a parameter two borrows above the owner was never one whose backing the body enters, though the body ran it; it now looks through every borrow (`Shape::handed`), and the call holds `Bk`'s clause row (R-BoundSupply clause 2). The base and master accepted this too. Unchecked, `effect-row` fires inside `app`.
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free} ground {heap, block, halt};
fn app(pp: &mut &mut Option<Arena>) -> Unit within soft { match replace(&mut **pp, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = arena[bk]();
        let v = Some<Arena>(a);
        let q = &mut v;
        app(&mut q);
        destroy v;
        1
    }
}
