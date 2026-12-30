// corpus.md §5.K.208 A-spawn-glue-of-a-type-param-beside-the-state ✅ the same in a clause, where the borrow is of the handler's own field (value 5)
// Found by breaking the self-hosted check: without what `Walk::meets` (beside.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 5
struct K: forget copy { v: Int }
struct D: destruct { y: Ref[home] K } drop { let y = self.y; y.v = 99; }
effect Go { tail op go() -> Int; }
fn end<T: destruct>(h: T, m: &Int) -> Int { destroy h; *m }
handler Hg[al: Alloc](k: Int) for Go { tail go() { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); end<D[a]>(D { y: y }, &self.k) } }
fn main[al: Alloc]() -> Int { with g = Hg[al](5) { g.go() } }
