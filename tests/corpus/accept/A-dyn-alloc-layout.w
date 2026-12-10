// corpus.md §5.W.18 A-dyn-alloc-layout ✅ R-Dyn: a `dyn` box's `alloc` is handed its block's layout, the literal's number then its captures laid out as a struct, and `free` the block (trace `alloc, 16, alloc, 24, free, free`)

// A box's block is a struct of the literal's number, an `Int`, then each capture at its type, in name order (`Index::dyn_layout`, decision 646): `inner` holds `c: u16` (8 + 2, padded to 16), `outer` holds `a: u8`, `b: u8` and the box `inner` (8 + 1 + 1, padded to 16, + 8). `free` is handed the block (decision 653), the captured box first; the native differential runs it with the same layouts.
//~ OUTCOME value 10
//~ TRACE alloc, 16, alloc, 24, free, free
fn say(n: usize) -> Unit { if n == 16usize { event("16") } else { if n == 24usize { event("24") } else { event("other") } } }
handler Trace[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); say(l.size); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Int {
    with t = Trace[alloc] {
        let c: u16 = 3u16;
        let inner = dyn[t] |x: Int| -> Int { if c == 3u16 { x *% 2 } else { 0 } };
        let a: u8 = 1u8;
        let b: u8 = 1u8;
        let outer = dyn[t] |x: Int| -> Int { if a == b { inner(x) +% 2 } else { 0 } };
        let r = outer(4);
        destroy outer;
        r
    }
}
