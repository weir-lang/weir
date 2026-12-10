// corpus.md §5.J R-bound-carrier-answer-within-owner ❌ R-BoundSupply: a `with` installed inside a `within` block has a clause that destroys its answer, the block's in-view `Arena` from outside, which has allocated over a backing whose clauses call a row-less extern (decision 10332)
// The clause destroys `R`, here the body's value, the arena, whose release runs its backing `bk`: the `with` records the backings of the owners its body's value is or holds where a clause may release it, as it records a budget's reclaimer (R-bound-carrier-answer-within), and the block holds `bk`'s closed clause row `{foreign}` (R-BoundSupply clauses 2, 7). Before, the release entered the backing at the `with`'s exit (R-Owner clause 9) but left the `with`'s effect without it. Unchecked, `effect-row` fires inside the block at the backing's extern call.
//~ ERROR R-BoundSupply @15
//~ UNCHECKED violation effect-row
extern "C" fn poke(a: Int) -> Int { a }
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { poke(1); up.alloc(l) } tail free(m: Mem[_]) { poke(1); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect K { linear op a() -> Unit; }
handler Done[pr: Process, al: Alloc] for K { linear a() cont k { let r = resume k(()); destroy r; pr.abort() } }
limit soft = names only {Alloc, Free, Process, K} ground {heap, block, halt};
fn main[pr: Process, al: Alloc]() -> Unit {
    with bk = Bk[al] {
        let a = arena[bk]();
        let y = alloc_ref(a, Q { x: 1 });
        let x = within soft { with h = Done[pr, al] { h.a(); a } };
        destroy x
    }
}
