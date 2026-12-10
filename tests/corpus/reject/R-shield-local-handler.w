// corpus.md §5.K.10 R-shield-local-handler ❌ R-Linear, W-Move

// `shield { with p = Stop { p.park() on_abort { discard v; }; () } }; discard v`: `Stop` is installed inside the shield, so `park` keeps its A edge and the guard may consume `v` (object-liveness monitor). `Stop` is installed inside the `shield`, so cancelling `park` is local control flow, not task cancellation: `park` keeps its A edge, the guard may run, and `v` is consumed on one path only (R-Linear).
//~ ERROR R-Linear @12
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
struct Tok: linear { n: Int }
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
fn main() -> Int {
    let v = Tok { n: 1 };
    shield { with p = Stop { p.park() on_abort { discard v; }; () } };
    discard v;
    0
}
