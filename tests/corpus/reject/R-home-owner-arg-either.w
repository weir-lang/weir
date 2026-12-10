// corpus.md §5.D.1 R-home-owner-arg-either ❌ R-Escape, W-Type: an owner argument that borrows either of two owners names no one region
// `if c { &mut a } else { &mut b }` joins `&mut Pool[a;]` and `&mut Pool[b;]`, which have no join below `&mut` (W-Type, core.md W-Type clause 7, decision 685; decision 677 made it W-Name). The `if` keeps the first branch's type, so `g: Gen[a] Node` after `destroy a` is R-Escape; unchecked, `g` survives `destroy a` (region-liveness monitor).
//~ ERROR W-Type @12
//~ ERROR R-Escape @14
//~ UNCHECKED violation region-liveness
struct Node: forget copy { key: Int, hits: Int }
fn mk(p: &mut Pool) -> Gen[p] Node { gen_new(*p, Node { key: 3, hits: 0 }) }
fn main[al: Alloc, pn: Panic]() -> Int {
    let a = pool[al]();
    let b = pool[al]();
    let c = true;
    let g = mk(if c { &mut a } else { &mut b });
    destroy a;
    let r = (*[pn] g).key;
    destroy b;
    r
}
