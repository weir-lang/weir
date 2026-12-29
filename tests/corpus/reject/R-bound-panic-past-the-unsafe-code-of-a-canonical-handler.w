// corpus.md §5.G R-bound-panic-past-the-unsafe-code-of-a-canonical-handler ❌ R-Bound: `put` performs on `canon Put<K>`, whose clause leaves `c.p` out of bounds while `idx` may panic, in `unsafe` code
//~ ERROR R-Bound @22
//~ UNCHECKED violation raw
struct Cell_: forget { p: Ptr[heap] Int }
pub fn idx[p: Panic](i: Int) -> Int { if i > 9 { p.panic("oob") } else { i } }
effect Put<Self_> { fallible op go(__self: &Self_, c: &mut Cell_, i: Int) -> Unit row { Panic }; }
struct K: forget copy { n: Int }
handler PutK[p: Panic] for Put<K> { fallible go(__self: &K, c: &mut Cell_, i: Int) { let old = c.p; unsafe { c.p = ptr_offset(old, 1000usize) }; let v = idx[p](i); unsafe { c.p = old; ptr_write(c.p, v) } } }
canon Put<K> = PutK;
pub fn put[p: Panic, a: Alloc[heap] {alloc: tail}](c: &mut Cell_, i: Int) -> Unit { let b = new[a] K { n: 1 }; destroy[a] b; with h = canon Put<K>[p] { h.go(&K { n: 1 }, c, i) } }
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
