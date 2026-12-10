// corpus.md §5.K.151 R-holds-token-portable-bound ❌ R-Bound: `twice` declares `ex: portable` and holds `ex` across its own migration: the supplied `Hop`, whose fields borrow the non-portable `a`, fails the bound, and nothing is left for the call's `holds_tokens` check
// A capability whose bound makes its token portable holds it across its migration as any portable token, checked in `twice`'s body; only a non-portable one is handed to the caller (`holds_tokens`, decision 1500), so the call reports the bound alone, not R-Migrate besides (decision 1540). Static only: `twice` reads nothing of `a`. (kills `src/check/edges.rs` `replace || with &&` in `Checker::defer_token_hold`'s `c.sig.portable_token() || moves.is_empty()`)
//~ ERROR R-Bound @10
struct A: forget affine { v: Int }
effect Exec { once op pause() -> Unit; }
handler Hop(r: &Int) for Exec shared strict { once pause() cont k { migrate(); resume k(()) } }
fn twice[ex: Exec portable]() -> Unit { ex.pause(); ex.pause(); event("twice") }
fn main() -> Int {
    let a = A { v: 1 };
    with ex = Hop(&a.v) { twice[ex]() };
    0
}
