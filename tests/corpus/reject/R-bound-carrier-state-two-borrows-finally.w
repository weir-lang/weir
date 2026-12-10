// corpus.md §5.J R-bound-carrier-state-two-borrows-finally ❌ R-BoundSupply: R-bound-carrier-state-two-borrows-owner with the arena released in the handler's `finally`, its `with` inside `within soft` (decision 10900)
// `finally` sees the fields as a clause does, so the field behind two borrows gets its stand-in (`may_carry`) and the release enters the backing `bk` at the `with`'s exit, inside the block: its closed row `{foreign}` is held there (R-BoundSupply clause 2). Unchecked, `effect-row` fires at the backing's extern call inside the block.
//~ ERROR R-BoundSupply @16
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
limit soft = names only {Alloc, Free, Kc} ground {heap, block, halt};
fn kill(q: &mut Option<Arena>) -> Unit { match replace(&mut *q, None<Arena>()) { Some(e) => { let y = alloc_ref(e, Q { x: 1 }); destroy e }, None => () } }
effect Kc { tail op go() -> Unit; }
handler Hc(mut p: &mut &mut Option<Arena>) for Kc { tail go() { () } finally { kill(&mut **self.p) } }
fn main[al: Alloc]() -> Int {
    with bk = Bk[al] {
        let a = Some<Arena>(arena[bk]());
        let r = &mut a;
        within soft { with kc = Hc(&mut r) { kc.go() } };
        destroy a;
        1
    }
}
