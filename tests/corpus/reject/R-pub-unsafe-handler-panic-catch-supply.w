// corpus.md §5.P.3 R-pub-unsafe-handler-panic-catch-supply ❌ R-Bound: R-pub-unsafe-panic-catch-supply with the `unsafe` code in a clause of a handler the `pub` function installs

// A handler has no interface of its own, so the function that installs it vouches for its clauses (decision 16320).
//~ ERROR R-Bound @28
//~ UNCHECKED violation raw
struct Cell_: forget { p: Ptr[heap] Int }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
effect Put { fallible op put(i: Int) -> Unit; }
handler InCell[p: Panic, a: Alloc[heap] {alloc: tail}](mut c: &mut Cell_) for Put {
    fallible put(i: Int) {
        unsafe { free_raw[a](self.c.p, 1usize) };
        let v = idx[p](i);
        unsafe { self.c.p = alloc_raw<Int>[a](1usize); ptr_write(self.c.p, v) }
    }
}
pub fn put[p: Panic, a: Alloc[heap] {alloc: tail}](c: &mut Cell_, i: Int) -> Unit { with q = InCell[p, a](c) { q.put(i) } }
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
