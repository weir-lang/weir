// corpus.md §5.K.4 A-onabort-terminal-block ✅ R-OnAbort An `on_abort` block may end in a terminal op

// --- shared setup ---
struct Tok: linear {}
fn finish(t: Tok) -> Unit { discard t }
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
// --- case ---
// its type is `!` (R-OnAbort).
//~ OUTCOME halt "abort"
//~ TRACE cleanup
fn main[t: Throw, pr: Process]() -> Unit {
    let tok = Tok {};
    let n = parse[t](0 -% 1) on_abort { finish(tok); event("cleanup"); pr.abort() };
    finish(tok)
}
//| fn main[t: Throw, pr: Process]() -> Unit {
//|     let tok = Tok {};
//|     let n = parse[t](0 - 1) on_abort { finish(tok); event("cleanup"); pr.abort() };
//|     finish(tok)
//| }
