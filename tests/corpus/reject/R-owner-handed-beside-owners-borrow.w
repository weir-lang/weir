// corpus.md §5.K.4 R-owner-handed-beside-owners-borrow ❌ R-Spawn: an owner is handed on beside a borrow of a struct that itself holds an arena, whose other field the owner's allocator writes when it is released: to a function that keeps a fact over the release, and in one struct to that struct's `drop`
//~ ERROR R-Spawn @22
//~ ERROR R-Spawn @24
// A borrow of what holds an owner is a borrow like another: what it reaches otherwise than through the backing counts (R-Spawn clause 26, decision 16639). R-owner-handed-beside-borrow has the borrow of a plain node.
//~ UNCHECKED violation fact
struct Node: destruct { v: Int, o: Arena }
handler Ws<r: region>[up: Alloc](y: Ref[r] Node) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn run(f: fn() -> Unit) -> Unit { f() }
fn use(o: &mut Option<Arena>, m: &Node) -> Int { if m.v < 10 { run(|| -> Unit { empty(&mut *o) }); need(m.v) } else { 0 } }
struct Glue: destruct { o: Option<Arena>, m: &Node } drop { let q = use(&mut self.o, self.m); () }
fn main[al: Alloc]() -> Int {
    let a = tracked_arena[al]();
    let y = alloc_ref(a, Node { v: 3, o: arena[al]() });
    let n = with b = Ws[al](y) { let o = mk[b]();
        use(&mut o, &*y) };
    with b = Ws[al](y) { let g = Glue { o: mk[b](), m: &*y };
        destroy g };
    destroy a;
    n
}
