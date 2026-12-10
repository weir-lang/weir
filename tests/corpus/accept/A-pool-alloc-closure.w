// corpus.md §5.K.178 A-pool-alloc-closure ✅ R-Owner: a region-polymorphic closure literal is called with an activated pool's `alloc`, an arena's and the root's, boxing a value through each; another hands the pool's on to a callee's `Alloc` parameter
// The one literal `mk` allocates through whatever `Alloc[r]` its call supplies: natively its function is built per allocator kind, the pool's binding its allocations to the pool passed (as an arena's binds its bump), so each block through `p.alloc` inside the closure, or inside the callee it hands `a` to, is a node of the pool no handle names, given back at `destroy p` (decision 1781; before, a pool's `alloc` handed to a closure left the native slice). Value 20 + 1 + 5 + 6 + 2, trace `s`.
//~ OUTCOME value 34
//~ TRACE s
struct Num: forget { v: Int }
struct S: destruct { n: Int } drop { event("s") }

fn boxed[a: Alloc](n: Int) -> Int {
    let b = new[a] Num { v: n };
    let v = b.v;
    destroy b;
    v
}

fn main[al: Alloc]() -> Int {
    let mk = for<r: region>[a: Alloc[r]] |n: Int| -> Box[r] Num { new[a] Num { v: n *% 2 } };
    let via = for<r: region>[a: Alloc[r]] |n: Int| -> Int { boxed[a](n) };
    let p = pool[al]();
    let v = with p {
        let b = mk[p.alloc](10);
        let n = b.v;
        destroy b;
        let s = new[p.alloc] S { n: 1 };
        let m = s.n;
        destroy s;
        n +% m +% via[p.alloc](5)
    };
    let ar = arena[al]();
    let w = with ar {
        let c = mk[ar.alloc](3);
        let x = c.v;
        destroy c;
        x
    };
    let d = mk[al](1);
    let e = d.v;
    destroy d;
    destroy p;
    v +% w +% e
}
