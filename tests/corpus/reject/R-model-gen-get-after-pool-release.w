// corpus.md §5.K.197 R-model-gen-get-after-pool-release ❌ R-Escape: `gen_get` of a handle after its pool is destroyed; unchecked, the region-liveness monitor fires at the read, in Kernel W (`genGetDo`) as in the interpreter
//~ ERROR R-Escape @9
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 3 });
    destroy p;
    gen_get[pn](g).key
}
