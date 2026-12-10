// corpus.md §5.K.10 A-shield-cancel-halts ✅ `shield`

// `with p = Stop { let v = Tok { n: 1 }; shield { p.park() }; discard v }`: `park` has no A edge, and `Stop`'s `cancel` halts (`halt "cancel of a suspension inside shield"`, trace `parked`). `park` is shielded, so it has no A edge and `v` needs no guard. `Stop` cancels anyway: cancelling a suspension inside `shield` halts, which promises no cleanup.
//~ OUTCOME halt "cancel of a suspension inside `shield`"
//~ TRACE parked
struct Tok: linear { n: Int }
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { event("parked"); cancel k } }
fn main() -> Int {
    with p = Stop { let v = Tok { n: 1 }; shield { p.park() }; discard v };
    0
}
