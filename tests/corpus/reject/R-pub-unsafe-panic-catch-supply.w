// corpus.md §5.P.3 R-pub-unsafe-panic-catch-supply ❌ R-Bound: a `pub fn` that frees raw storage and writes new storage after a call that may panic is supplied `CatchPanic`

// Its `unsafe` code relies on an invariant inference does not see, so its undeclared `panic` is `terminal`, and only `{panic: raise}` says that it stands an unwinding panic (decision 16320, found by review). Unchecked, the panic unwinds between the two and `main`, which writes no `unsafe`, reads freed storage.
//~ ERROR R-Bound @24
//~ UNCHECKED violation raw
struct Cell_: forget { p: Ptr[heap] Int }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
pub fn put[p: Panic, a: Alloc[heap] {alloc: tail}](c: &mut Cell_, i: Int) -> Unit {
    unsafe { free_raw[a](c.p, 1usize) };
    let v = idx[p](i);
    unsafe { c.p = alloc_raw<Int>[a](1usize); ptr_write(c.p, v) }
}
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
