// corpus.md §5.K.208 A-spawn-glue-of-a-type-param-beside-an-int ✅ `end` ends a value whose `drop` writes the arena's cell while it holds a borrow of `x`, an `Int` of a local, where no such write lands (value 1)
// Found by breaking the self-hosted check: without what `Walk::meets` (beside.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 1
struct K: forget copy { v: Int }
struct D: destruct { y: Ref[home] K } drop { let y = self.y; y.v = 99; }
fn end<T: destruct>(h: T, m: &Int) -> Int { destroy h; *m }
fn main[al: Alloc]() -> Int { let a = arena[al](); let y = alloc_ref(a, K { v: 3 }); let x = 1; end<D[a]>(D { y: y }, &x) }
