// corpus.md §5.K.208 R-spawn-box-that-holds-a-borrow-beside-a-writer ❌ R-Spawn: `use` takes an arena whose `free` writes a node, beside a box of a generic struct that holds a borrow of that node
// Found by breaking the self-hosted check: with a mutant of `typed` (cells.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Spawn @10
//~ UNCHECKED outcome
struct SY<T: forget>: forget { y: T, k: Int }
struct Z: destruct { n: Int, s: Atomic[Int] }
handler Ws<r: region>[up: Alloc](y: Ref[r] Z) for Alloc region up shared { tail alloc(l: Layout) { up.alloc(l) } tail free(q: Mem[_]) { let y = self.y; y.n = 99; up.free(q) } tail resize(q: &mut Mem[_], l: Layout) {} }
fn use(o: Arena, mm: &Box[_] SY<&Z>) -> Int { 0}
fn main[al: Alloc]() -> Int {  let a = tracked_arena[al](); let y = alloc_ref(a, Z { n: 3, s: atomic(1) });
  let r0 = with b = Ws[al](y) { let mb = new[al]SY<&Z> { y: &*y, k: 1 }; let s = arena[b](); use(s, &mb) ; destroy mb;}; destroy a; 0}
