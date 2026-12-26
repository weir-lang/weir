// corpus.md §5.K.4 R-owner-release-in-callee-writes-fact ❌ R-EntryFact: code handed the slot an owner lies in releases it, running its backing's `free` clause, which writes what the caller's fact read through a borrow rests on
// The call entered the backing the argument brings and never wrote what its clauses write (decision 16578): a function that overwrites the slot or replaces what it holds, a callback and an op. A-owner-release-in-callee-writes-fact has the neighbours.
//~ ERROR R-EntryFact @20
//~ ERROR R-EntryFact @24
//~ ERROR R-EntryFact @28
//~ ERROR R-EntryFact @32
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Em { tail op empty(h: &mut Option<Arena>) -> Unit; }
handler Emp for Em { tail empty(h: &mut Option<Arena>) { *h = None<Arena>() } }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, K { v: 1 }); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn over<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = mk[b](); if p.v < 10 { empty(&mut o); need(p.v) } else { 0 } }
}
fn take(h: &mut Option<Arena>) -> Unit { let old = replace(h, None<Arena>()); () }
fn replaced<r: region>[al: Alloc](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = mk[b](); if p.v < 10 { take(&mut o); need(p.v) } else { 0 } }
}
fn called<r: region>[al: Alloc](y: Ref[r] K, f: fn(&mut Option<Arena>) -> Unit) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = mk[b]();
        if p.v < 10 { f(&mut o); need(p.v) } else { 0 } }
}
fn performed<r: region>[al: Alloc, e: Em](y: Ref[r] K) -> Int {
    with b = Wr[al](y) { let p = &*y; let o = mk[b]();
        if p.v < 10 { e.empty(&mut o); need(p.v) } else { 0 } }
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    let n = over[al](y) +% replaced[al](y) +% called[al](y, |h: &mut Option<Arena>| -> Unit { *h = None<Arena>() });
    with e = Emp { performed[al, e](y) }
}
