// corpus.md §5.J A-bound-carrier-answer-within-owner-quiet ✅ R-BoundSupply: R-bound-carrier-answer-within-owner's neighbour: the arena's backing runs nothing beyond `up`, so the release the `with` records is within `soft` (decision 10332)
// The `with` records `bk` as run where `Done`'s clause destroys the arena; its closed row is within `soft`. The clause then aborts the process.
//~ OUTCOME halt "abort"
struct Q: forget copy { x: Int }
handler Bk[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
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
