// corpus.md §5.J A-bound-carrier-state-two-borrows-owner-quiet ✅ R-BoundSupply: R-bound-carrier-state-two-borrows-owner's neighbour, its backing running nothing beyond `up`: a handler whose state reaches an `Option<Arena>` behind two borrows is used inside `within soft`; its clause takes the arena out, allocates through it and destroys it (decision 10900)
// The clause enters the backing of the arena behind two borrows, `bk`, whose closed row `soft` admits, and the run steps where the check entered it (`explore --conform`). Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
