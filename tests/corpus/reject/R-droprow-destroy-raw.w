// corpus.md §5.K.207 R-droprow-destroy-raw ❌ R-DropRow, R-TypeBound: `destroy_raw` runs the glue of what the slot holds, which needs a `Tick`: with none in scope, and in a function that says nothing of what ends its `T`
// Found by selfhost/fuzz (651367424): the self-hosted check judged only where the storage goes.
//~ ERROR R-DropRow @10
//~ ERROR R-TypeBound @11
//~ UNCHECKED violation ambient
effect Tick { tail op tick(n: Int) -> Unit; }
struct D: destruct { v: Int } drop[t: Tick] { t.tick(self.v) }
fn slot[al: Alloc](v: Int) -> Ptr[_] D { let p = alloc_raw<D>[al](1usize); unsafe { ptr_write(p, D { v: v }) }; p }
fn ends<T>[f: Free](p: Ptr[_] T) -> Unit { unsafe { destroy_raw[f](p); free_raw[f](p, 1usize) } }
fn one[f: Free](p: Ptr[_] D) -> Unit { unsafe { destroy_raw[f](p); free_raw[f](p, 1usize) } }
fn main[al: Alloc, f: Free]() -> Unit { one[f](slot[al](1)); ends<D>[f](slot[al](2)) }
