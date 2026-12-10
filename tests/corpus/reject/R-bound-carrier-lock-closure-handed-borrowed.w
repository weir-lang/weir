// corpus.md §5.J R-bound-carrier-lock-closure-handed-borrowed ❌ R-BoundSupply: inside `within soft`, a `with_lock` closure literal takes the arena out of its parameter, a handed `Mutex[&mut Option<Arena>]`'s payload, allocates through it and destroys it; the backing calls a row-less extern (decision 7258)
// The closure's use makes a stand-in for the owner its caller handed behind a borrow, renamed onto the payload once the body has run, admitted only where `h` is itself within `soft` (R-BoundSupply clause 4). Decision 7258's fix extended this to a budget behind a borrow; this rewrite over an owner, from the budget case of the same name, pins the owner path it shares. Unchecked, `effect-row` fires at the backing's extern call inside the block.
//~ ERROR R-BoundSupply @9
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Lock} ground {heap, block, halt};
fn h[lk: Lock](m: &Mutex[&mut Option<Arena>]) -> Unit { within soft { lk.with_lock(m, |x: &mut &mut Option<Arena>| -> Unit { match replace(&mut **x, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }) } }
fn main[al: Alloc, lk: Lock]() -> Int {
    with bk = Bk[al] {
        let v = Some<Arena>(arena[bk]());
        let m = mutex<&mut Option<Arena>>(&mut v);
        h[lk](&m);
        destroy m;
        destroy v;
        1
    }
}
