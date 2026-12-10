// corpus.md §5.W.18 A-dyn-alloc-abort-destroys ✅ R-Dyn: a `dyn` box owns the boxes it captures from its allocation on: an aborting `alloc` destroys them before the unwind leaves (`value ()` on every path, trace `free, free`)

// The allocator aborts on a `coin()` path. Where `outer`'s allocation aborts, `inner` is already its operand, as a `new`'s fields are (R-Dyn clause 1, R-Edge clause 11, decision 646), so the unwind destroys it and its block is freed (trace `free`); natively too, where an unguarded capture would leak it.
//~ OUTCOME value ()
//~ TRACE free, free
//~ EVERY value ()
handler Pool[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { if coin() { abort(()) } else { up.alloc(l) } } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Unit {
    with t = Pool[alloc] {
        let k = 1;
        let inner = dyn[t] |x: Int| -> Int { x +% k };
        let outer = dyn[t] |x: Int| -> Int { inner(x) };
        destroy outer
    }
}
