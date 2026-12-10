// corpus.md §5.K.197 R-model-gen-after-pool-release ❌ R-Escape: a `Gen` handle dereferenced, under its `Panic` check, after its pool is destroyed; unchecked, the region-liveness monitor fires at the read, in Kernel W (`genGuard` over a released pool) as in the interpreter
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 3 });
    destroy p;
    (*[pn] g).key
}
