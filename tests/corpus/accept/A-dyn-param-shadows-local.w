// corpus.md §5.K.48 A-dyn-param-shadows-local ✅ R-Dyn: a `dyn` closure's parameter named like a local of the code it is boxed in captures nothing: the box holds only the literal's number (trace `alloc, 8, free`)
// (kills `src/check/dynbox.rs:24:56: replace && with || in dyn_capture_names`) a name the literal binds as a parameter is no capture though a local of the enclosing code has it: the box's block (`Index::dyn_layout`) holds the literal's number alone, 8 bytes, not a `u16` copy of `c` besides.
//~ OUTCOME value 8
//~ TRACE alloc, 8, free
fn say(n: usize) -> Unit { if n == 8usize { event("8") } else { event("other") } }
handler Trace[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { event("alloc"); say(l.size); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Int {
    with t = Trace[alloc] {
        let c: u16 = 3u16;
        let f = dyn[t] |c: Int| -> Int { c *% 2 };
        let r = f(4);
        destroy f;
        if c == 3u16 { r } else { 0 }
    }
}
