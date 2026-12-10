// corpus.md §5.J R-bound-carrier-op-borrowed-owner ❌ R-BoundSupply: inside `within soft`, a perform hands its clause an `Option<Arena>` behind two borrows, which the clause takes out, allocates through and destroys; the arena's backing calls a row-less extern (decision 10331)
// The clause is unseen at the perform, which enters an argument where the op's parameter type may carry (`may_carry`): before, its owner arm looked through one borrow (`may_hold_owner`) while its budget arm, R-bound-carrier-op-borrowed-budget's, looked through any number. Now an owner behind any number of borrows is entered (`Shape::handed`): the backing `bk`'s closed row `{foreign}` is held in the block (R-BoundSupply clause 2). Unchecked, `effect-row` fires at the backing's extern call inside the block.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect K { tail op kill(x: &mut &mut Option<Arena>) -> Unit; }
handler KH for K { tail kill(x: &mut &mut Option<Arena>) { match replace(&mut **x, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } } }
limit soft = names only {Alloc, Free, K} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let v = Some<Arena>(arena[bk]());
        let p = &mut v;
        with k = KH { within soft { k.kill(&mut p) } };
        destroy v;
        1
    }
}
