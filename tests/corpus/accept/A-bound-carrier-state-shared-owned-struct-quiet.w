// corpus.md §5.J A-bound-carrier-state-shared-owned-struct-quiet ✅ R-BoundSupply: R-bound-carrier-state-shared-owned-struct's neighbour, its backing running nothing beyond `up`: a handler whose state is a shared borrow of a shared borrow of a struct owning an arena is handed to a callee `within soft`; its clause reads the inner borrow out of the field and allocates through the arena (decision 10900)
// The `with` carries the backing `bk`, whose closed row `soft` admits, into `kc`'s clause row; the run steps where the check entered it (`explore --conform`). Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
