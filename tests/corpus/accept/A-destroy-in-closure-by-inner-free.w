// corpus.md §5.K.207 A-destroy-in-closure-by-inner-free ✅ R-DropRow: `destroy` in a closure frees through the innermost `Free` in scope where the closure is written, a handler installed around it, though the closure's text names the outer allocator first
// Value 0, trace `H`.
//~ OUTCOME value 0
//~ TRACE H
struct N: forget { x: Int }
handler H[b: Free] for Free region b shared { tail free(p: Mem[_]) { event("H"); b.free(p) } }
fn main[al: Alloc, fr: Free]() -> Int {
    with c = H[fr] { let k = || -> Unit { let x = new[al] N { x: 2 }; destroy x }; k() };
    0
}
