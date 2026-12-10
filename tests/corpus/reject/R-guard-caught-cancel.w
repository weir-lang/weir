// corpus.md §5.K.8 R-guard-caught-cancel ❌ W-ExplicitDrop, W-Move

// `Stop` cancels `k`, so `park` aborts to the `with`: the guard destroys `g` and the `with` returns normally. Past it, `g` is destroyed on one path only, and `destroy g` may destroy it twice (object-liveness monitor). `Stop` cancels `k`: the abort runs the guard, which destroys `g`, and the `with` returns normally. Past the `with`, `g` is destroyed on the abort path only.
//~ ERROR W-ExplicitDrop @12
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
struct G: destruct { n: Int } drop { event("drop") }
effect Park { once op park() -> Unit; }
handler Stop for Park { once park() cont k { cancel k } }
fn main() -> Int {
    let g = G { n: 1 };
    with p = Stop { p.park() on_abort { destroy g; }; };
    destroy g;
    0
}
//| let g = G { n: 1 };
//| with p = Stop { p.park() on_abort { destroy g; }; };
//| destroy g;
