// corpus.md §5.K.4 R-owner-handed-in-borrowed-struct ❌ R-Spawn: a struct holding an owner beside a borrow of what the owner's allocator writes when it is released is handed on by `&mut`, to a function that keeps a fact over the release
//~ ERROR R-Spawn @23
// The allocator's instance reaches the node through the same local as the struct's borrow. Only of a borrow of an owner alone does what that instance reaches lie in storage of the backing's own (R-Spawn clause 26); R-owner-handed-beside-borrow hands the struct by value.
//~ UNCHECKED violation fact
struct K: forget copy { v: Int }
handler Wr<r: region>[up: Alloc](y: &Ref[r] K) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { let y = *self.y; y.v = 99; up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct Both: forget { o: Option<Arena>, p: &K }
fn need(x: Int) -> Int requires x < 10 { x }
fn mk[b: Alloc]() -> Option<Arena> { let a = arena[b](); let r = alloc_ref(a, 1); Some<Arena>(a) }
fn empty(h: &mut Option<Arena>) -> Unit { *h = None<Arena>() }
fn run(f: fn() -> Unit) -> Unit { f() }
fn both(o: &mut Option<Arena>, m: &K) -> Int { if m.v < 10 { run(|| -> Unit { empty(&mut *o) }); need(m.v) } else { 0 } }
fn use(b: &mut Both) -> Int { both(&mut b.o, b.p) }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, K { v: 3 });
    with b = Wr[al](&y) {
        let g = Both { o: mk[b](), p: &*y };
        use(&mut g) }
}
