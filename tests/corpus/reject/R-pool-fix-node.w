// corpus.md §5.D.1 R-pool-fix-node ❌ R-GenCheck
// A pool may move a live node to other storage (R-GenCheck clause 9), so `gen_new` admits only a movable node type: a `fix` struct is R-GenCheck, as a `Mutex[Pin]` is W-Type, and a movable one beside it is admitted (decision 4760).
//~ ERROR R-GenCheck @9
struct Pin: forget fix { n: Int }
struct Loose: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let _a = gen_new(p, Loose { n: 1 });
    let _b = gen_new(p, Pin { n: 2 });
    destroy p;
    0
}
