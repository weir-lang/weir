// corpus.md §5.P A-bound-migrates-loop-first-token ✅ `pub fn spin[y: E row {} migrates](n: Int)`, the program's first function, performs `y.op()` first in a `loop`: it holds `y` across its own op

// The back edge keeps `y` live across `y.op()`, which may migrate inline: the hold is the caller's to check (`holds_tokens`), so the declared bound needs no `portable`, as for any other function. Liveness lost a loop body's first position when it was the program's first, which left `y` behind at the migration and rejected its use in the next iteration (R-Bound, `y: portable`; decision 12170). Value 2, trace `op, op, op`.
//~ OUTCOME value 2
//~ TRACE op, op, op
effect E { tail op op() -> Unit row {}; }
pub fn spin[y: E row {} migrates](n: Int) -> Int {
    loop {
        y.op();
        if n > 1 { return n } else { () };
        n = n +% 1;
    }
}
handler H for E { tail op() { event("op") } }
fn main() -> Int {
    with h = H { spin[h](0) }
}
