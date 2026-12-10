// corpus.md §5.W R-panic-site-edge ❌ R-Edge(A)
// A trapping built-in (`add[p]`) charges the supplied `Panic` capability's effect: under a catching `raise` `Panic` handler it takes an A edge that an unguarded linear local (`tx: Tx`) cannot cross (`UNCHECKED violation linear` when the addition overflows).
//~ ERROR R-Edge @12
//~ UNCHECKED violation linear
struct Tx: linear { v: u8 }
handler CatchPanic for Panic {
    raise panic(m: Str) { event(m); 0u8 }
}
fn main() -> u8 {
    with cp = CatchPanic {
        let tx = Tx { v: 1u8 };
        let s = add[cp](250u8, 10u8);
        discard tx;
        s
    }
}
