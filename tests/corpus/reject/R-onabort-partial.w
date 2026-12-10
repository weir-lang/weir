// corpus.md §5.K.4 R-onabort-partial ❌ R-Edge The guard consumes only `a`; `b` stays unguarded across the abort (R-OnAbort, R-Edge)

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---

//~ ERROR R-Edge @14
//~ UNCHECKED violation linear
fn main[t: Throw]() -> Unit {
    let a = Tok {};
    let b = Tok {};
    let n = parse[t](0 -% 1) on_abort { finish(a) };
    finish(a);
    finish(b)
}
//| fn main[t: Throw]() -> Unit {
//|     let a = Tok {};
//|     let b = Tok {};
//|     let n = parse[t](0 - 1) on_abort { finish(a) };
//|     finish(a);
//|     finish(b)
//| }
