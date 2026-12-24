// corpus.md §5.P.3 R-pub-unsafe-helper-panic-catch-supply ❌ R-Bound: R-pub-unsafe-panic-catch-supply with the `unsafe` code in private functions the `pub` one calls, which cannot panic

// The panic is `put`'s own, between the two calls, so what it reaches need take no `Panic` (decision 16320, found by review).
//~ ERROR R-Bound @22
//~ UNCHECKED violation raw
struct Cell_: forget { p: Ptr[heap] Int }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
fn release[a: Alloc[heap] {alloc: tail}](c: &mut Cell_) -> Unit { unsafe { free_raw[a](c.p, 1usize) } }
fn refill[a: Alloc[heap] {alloc: tail}](c: &mut Cell_, v: Int) -> Unit { unsafe { c.p = alloc_raw<Int>[a](1usize); ptr_write(c.p, v) } }
pub fn put[p: Panic, a: Alloc[heap] {alloc: tail}](c: &mut Cell_, i: Int) -> Unit { release[a](c); let v = idx[p](i); refill[a](c, v) }
pub fn make[a: Alloc[heap] {alloc: tail}]() -> Cell_ { let c = unsafe { Cell_ { p: alloc_raw<Int>[a](1usize) } }; unsafe { ptr_write(c.p, 1) }; c }
pub fn get(c: &Cell_) -> Int { unsafe { ptr_read(c.p) } }
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); () } }
handler Never[f: Fatal, up: Alloc[heap]] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) on_abort { f.fatal("oom") } }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn main[al: Alloc[heap], f: Fatal]() -> Int {
    with a = Never[f, al] {
        let c = make[a]();
        with p = CatchPanic { put[p, a](&mut c, 12) };
        get(&c)
    }
}
