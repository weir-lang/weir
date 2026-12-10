// corpus.md §5.J R-bound-carrier-state-shared-owned-struct ❌ R-BoundSupply: a handler whose state is a shared borrow of a shared borrow of a struct owning an arena is handed to a callee `within soft`; its clause reads the inner borrow out of the field and allocates through the arena (decision 10900)
// Besides `may_carry`, the read `*self.p` lies below a deref of the field, where finding the field a path of `self` lies in stopped (`self_field_path`), so the read dropped the field's stand-in: it now walks every deref (`self_root_field`). The `with` carries the backing `bk` into `kc`'s clause row, which the call `rtc[kc]()` holds against `soft` (R-BoundSupply clauses 1–2). Unchecked, `effect-row` fires at the backing's extern call inside `rtc`.
//~ ERROR R-BoundSupply @19
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
struct Ow: forget { a: Arena, h: Option<Ref[home] Q> }
limit soft = names only {Alloc, Free, Kc} ground {heap, block, halt};
fn sp(q: &Ow) -> Unit { let y = alloc_ref((*q).a, Q { x: 1 }); () }
effect Kc { tail op go() -> Unit; }
fn rtc[kc: Kc]() -> Unit within soft { kc.go() }
handler Hc(p: &&Ow) for Kc { tail go() { sp(*self.p) } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let s = arena[bk]();
        let c = Ow { a: s, h: None<Ref[s] Q>() };
        let r = &c;
        with kc = Hc(&r) { rtc[kc]() };
        1
    }
}
