// corpus.md §5.J A-bound-carried-owner-two-borrows-quiet ✅ R-BoundSupply: R-bound-carried-owner-two-borrows's neighbour: the clause the carried capability runs does nothing (decision 7280)
// The carried capability's closed clause row is empty, within `soft`.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) {  up.alloc(l) } tail free(m: Mem[_]) {  up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
