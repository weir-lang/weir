// corpus.md §5.K.4 A-held-owner-loop-refilled ✅ R-Owner: a slot an iteration fills holds its arena at the head of the next, whose store releases it
// The loop's head took the slot as its entry left it, unset (decision 15985). Each `free` is traced where the store or the loop's end drops it.
//~ OUTCOME value 1
//~ TRACE stored, free, stored, free, stored, end, free
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn main[al: Alloc]() -> Int { with t = Bk[al]("free") {
    let u: Op = uninit;
    for i in 0..3 { u = Op { a: mk[t](), n: i }; event("stored") };
    event("end");
    1
} }
