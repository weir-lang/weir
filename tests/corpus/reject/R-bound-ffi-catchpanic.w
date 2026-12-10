// corpus.md §5.P.1 R-bound-ffi-catchpanic ❌ R-Bound

// A-bound-ffi-infers-terminal with `sorted[cp](200)` under `CatchPanic` (`raise panic`), with a note at `sort_by(n, cmp)`, the line that forced `panic: terminal`. Unchecked, the panic unwinds across the `"C"` frame of `sort_by` (foreign-unwind monitor).
//~ ERROR R-Bound @12
//~ UNCHECKED violation foreign-unwind
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
extern "C" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn sorted[p: Panic](n: Int) -> Int {
    let cmp = |a: Int, b: Int| -> Int { if a > 100 { p.panic("cmp") } else { a -% b } };
    sort_by(n, cmp)
}
fn main() -> Int { with cp = CatchPanic { sorted[cp](200) } }
