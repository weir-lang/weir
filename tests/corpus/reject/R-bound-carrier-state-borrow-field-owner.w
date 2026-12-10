// corpus.md §5.J R-bound-carrier-state-borrow-field-owner ❌ R-BoundSupply: a handler whose state borrows a struct whose borrow field reaches an `Option<Arena>` is handed to a callee `within soft`; its clause takes the arena out, allocates through it and destroys it (decision 10900)
// The owner lies behind a borrow inside a borrowed struct's field, which `may_hold_owner` never looked through: now `may_carry` does (`Shape::handed`), so the field `p` gets its stand-in, the `with` carries the backing `bk` into `kc`'s clause row, and the call `rtc[kc]()` holds that row `{…, foreign, …}` against `soft` (R-BoundSupply clauses 1–2). Unchecked, `effect-row` fires at the backing's extern call inside `rtc`.
//~ ERROR R-BoundSupply @18
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Kc} ground {heap, block, halt};
fn kill(q: &mut Option<Arena>) -> Unit { match replace(&mut *q, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
effect Kc { tail op go() -> Unit; }
fn rtc[kc: Kc]() -> Unit within soft { kc.go() }
struct W1: forget { p: &mut Option<Arena> }
handler Hc(mut p: &mut W1) for Kc { tail go() { kill(&mut *(*self.p).p) } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = Some<Arena>(arena[bk]());
        let w = W1 { p: &mut a };
        with kc = Hc(&mut w) { rtc[kc]() };
        destroy a;
        1
    }
}
