// corpus.md §5.D.1 A-pool-activation-alloc ✅ An activated pool's `alloc` boxes values in the pool's region, reclaimed by its `free` (value 9)

// The native lowering once used the pool's handle as an arena and bumped into it, corrupting the pool before `destroy p`; each block through `p.alloc` is now a node of the pool, given back at its release (decision 884).
//~ OUTCOME value 9
struct S: forget { n: Int }
fn main[al: Alloc]() -> Int {
    let p = pool[al]();
    let v = with p { let b = new[p.alloc] S { n: 4 }; let n = b.n; destroy b; n };
    let w = with p { let c = new[p.alloc] S { n: 5 }; let m = c.n; destroy c; m };
    destroy p;
    v +% w
}
