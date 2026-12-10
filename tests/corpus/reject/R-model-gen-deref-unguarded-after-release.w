// corpus.md §5.K.197 R-model-gen-deref-unguarded-after-release ❌ R-Escape, R-GenCheck: R-model-gen-after-pool-release with `*g` naming no `Panic` capability; unchecked, the region-liveness monitor fires at the read, in Kernel W (`genNode` over a released pool) as in the interpreter
//~ ERROR R-Escape @10
//~ ERROR R-GenCheck @10
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, Node { key: 3 });
    destroy p;
    (*g).key
}
