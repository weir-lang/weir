// corpus.md §5.W.8 R-init-guard-linear-abort ❌ R-Edge: an `on_abort` block initialises a linear local on an abort that ends it
// `k` is uninitialised at the throw, and the guard initialises it whole: the abort path ends `k` holding a linear `Tok` nothing consumes, judged where the path ends it like any value it ends (R-Edge clause 5, R-Init clause 4). R-Linear until decision 3060, which judges every value an abort ends in one place. Run unchecked, the token is unconsumed (decision 837).
//~ ERROR R-Edge @9
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
fn main[t: Throw]() -> Int {
    let k: Tok = uninit;
    if coin() {
        t.throw("m") on_abort {
            k = Tok { n: 1 };
        }
    } else { () };
    k = Tok { n: 2 };
    discard k;
    0
}
