// corpus.md §5.K.4 R-owner-handed-beside-borrow ❌ R-Spawn: an owner is handed on beside a borrow of what its allocator writes when it is released, which the code handed both reads before and after: to a function, a callback, an op, a handler's fields, the holder of a lock, a struct's `drop`, in one struct
//~ ERROR R-Spawn @31
//~ ERROR R-Spawn @37
//~ ERROR R-Spawn @39
//~ ERROR R-Spawn @41
//~ ERROR R-Spawn @43
//~ ERROR R-Spawn @45
//~ ERROR R-Spawn @47
//~ ERROR R-Spawn @49
//~ ERROR R-Spawn @51
// That code takes the borrow for frozen (R-Spawn clause 26, decision 16635). A capability handed beside the owner counts by what its state reaches.
//~ UNCHECKED violation noalias
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Both: forget { o: Option<Arena>, p: &K }
effect Em { tail op em(h: &mut Option<Arena>, y: &K) -> Int; }
effect Rd { tail op rd(h: &mut Option<Arena>) -> Int; }
handler Emp for Em { tail em(h: &mut Option<Arena>, y: &K) { let n = y.v; *h = None<Arena>(); n +% y.v } }
handler Held(mut o: &mut Option<Arena>, y: &K) for Rd { tail rd(h: &mut Option<Arena>) { *self.o = None<Arena>(); self.y.v } }
handler Reads<r: region>(y: Ref[r] K) for Rd { tail rd(h: &mut Option<Arena>) { let y = self.y; *h = None<Arena>(); y.v } }
struct Glue: destruct { o: Option<Arena>, y: &K } drop { let n = empty(&mut self.o, self.y); () }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>, y: &K) -> Int { let n = y.v; *h = None<Arena>(); n +% y.v }
fn both(b: Both) -> Int { empty(&mut b.o, b.p) }
fn called<r: region>[al: Alloc](y: Ref[r] K, f: fn(&mut Option<Arena>, &K) -> Int) -> Int {
    with b = Wr[al](y) { let o = mk[b]();
        f(&mut o, &*y) }
}
fn main[al: Alloc, l: Lock]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = with b = Wr[al](y) { let o = mk[b]();
        empty(&mut o, &*y) };
    n = with b = Wr[al](y) { let o = mk[b](); with e = Emp {
        e.em(&mut o, &*y) } };
    n = with b = Wr[al](y) { let o = mk[b](); let q = None<Arena>();
        with s = Held(&mut o, &*y) { s.rd(&mut q) } };
    n = with b = Wr[al](y) { let o = mk[b](); with s = Reads(y) {
        s.rd(&mut o) } };
    n = with b = Wr[al](y) {
        both(Both { o: mk[b](), p: &*y }) };
    n = with b = Wr[al](y) { let m = mutex<Option<Arena>>(mk[b]());
        l.with_lock(&m, |h: &mut Option<Arena>| -> Int { *h = None<Arena>(); y.v }) };
    with b = Wr[al](y) { let g = Glue { o: mk[b](), y: &*y };
        destroy g };
    with b = Wr[al](y) { let t = tracked_arena[al](); let g = alloc_ref(t, Glue { o: mk[b](), y: &*y });
        destroy t };
    n +% called[al](y, |h: &mut Option<Arena>, k: &K| -> Int { let c = k.v; *h = None<Arena>(); c +% k.v })
}
