// corpus.md §5.K.196 A-mut-gate-box-of-box-frees-both ✅ `new[c] (e)` of a box is a new box holding it: destroying the outer box runs the inner struct's glue once and frees both blocks, each through the counting allocator (trace `alloc, alloc, drop, free, free`, value 7)
// (kills `src/interp/place.rs:367:20: delete ! in M<'a, 'p, 't>::box_value`, `368:21: replace && with || in M<'a, 'p, 't>::box_value`, as of 84896eb4, under which the outer box was the inner box's object itself, given the second block as its storage, so the first block was never freed (one `free`))
//~ OUTCOME value 7
//~ TRACE alloc, alloc, drop, free, free
struct G: destruct { x: Int } drop { event("drop") }
handler Count[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc]() -> Int {
    with a = Count[al] {
        let bb = new[a] (new[a] G { x: 7 });
        let y = bb.x;
        destroy bb;
        y
    }
}
