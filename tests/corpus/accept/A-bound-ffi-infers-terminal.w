// corpus.md §5.P.1 A-bound-ffi-infers-terminal ✅ `fn sorted[p: Panic](n: Int) -> Int { let cmp = |a: Int, b: Int| -> Int { if a > 100 { p.panic("cmp") } else { a - b } }; sort_by(n, cmp) }` passes a comparator that panics to `extern "C" fn sort_by`

// Inference narrows `panic` from `raise` to `terminal`, which the root `Panic` satisfies, so `sorted[p](5) + sorted[p](200)` halts inside `sort_by` instead of unwinding across it. Halt "cmp", trace `fatal:cmp` (§8.8).
//~ OUTCOME halt "cmp"
//~ TRACE fatal:cmp
extern "C" fn sort_by(n: Int, cmp: fn(Int, Int) -> Int) -> Int { cmp(n, 1) }
fn sorted[p: Panic](n: Int) -> Int {
    let cmp = |a: Int, b: Int| -> Int { if a > 100 { p.panic("cmp") } else { a -% b } };
    sort_by(n, cmp)
}
fn main[p: Panic]() -> Int { sorted[p](5) +% sorted[p](200) }
