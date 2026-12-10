// corpus.md §5.J R-bound-carrier-state-two-borrows-owner ❌ R-BoundSupply: a handler whose state reaches an `Option<Arena>` behind two borrows is used inside `within soft`; its clause takes the arena out, allocates through it and destroys it, and the arena's backing calls a row-less extern (decision 10900)
// Handler code sees its fields as a callee its parameters: a field that may carry gets the stand-in of what its constructor argument brought (`Ctx::self_backs`). That was asked of `may_hold_owner`, which looked through one borrow, so `Hc`'s clause entered no backing and the `with` carried none into `kc`'s clause row. Now every carrier question is `may_carry`'s, through any number of borrows: the backing `bk`'s closed row `{foreign}` is held in the block, and so is `kc`'s (R-BoundSupply clause 2). Unchecked, `effect-row` fires at the backing's extern call inside the block.
//~ ERROR R-BoundSupply @17
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Kc { tail op go() -> Unit; }
handler Hc(mut p: &mut &mut Option<Arena>) for Kc {
    tail go() { match replace(&mut **self.p, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
}
limit soft = names only {Alloc, Free, Kc} ground {heap, block, halt};
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = Some<Arena>(arena[bk]());
        let r = &mut a;
        with kc = Hc(&mut r) { within soft { kc.go() } };
        destroy a;
        1
    }
}
