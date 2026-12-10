// corpus.md §5.J A-bound-carrier-op-borrowed-owner-quiet ✅ R-BoundSupply: R-bound-carrier-op-borrowed-owner's neighbour: the arena's backing runs nothing beyond `up`, so the row the perform enters is within `soft` (decision 10331)
// The perform enters the backing of the arena behind two borrows, `bk`, whose closed row `soft` admits. Value 1.
//~ OUTCOME value 1
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
