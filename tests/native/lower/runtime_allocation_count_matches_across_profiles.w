// The differential's allocation counter is live: one arena chunk, heap boxes, a pool's objects and
// slot table, and an `Rc` cell each count once, at -O0 and -O2, and a halt still reports.
// Replaces tests/native.rs `runtime_allocation_count_matches_across_profiles`.
struct P: forget { x: Int }
struct Node: forget copy { val: Int }
fn kill<r: region>[f: Free[r]](b: Box[r] P) -> Int { let v = b.x; destroy b; v }
fn main[al: Alloc, fr: Free, f: Fatal]() -> Int {
    let a = arena[al]();
    let b1 = with a { new[a.alloc] P { x: 1 } };
    let b2 = with a { new[a.alloc] P { x: 2 } };
    let h1 = new[al] P { x: 10 };
    let p = pool[al]();
    let g1 = gen_new(p, Node { val: 100 });
    let g2 = gen_new(p, Node { val: 200 });
    destroy p;
    let r = rc[al](P { x: 5 });
    let base = kill[a.free](b1) +% kill[a.free](b2) +% kill[fr](h1) +% (*r).x;
    destroy r;
    if coin() {
        let h2 = new[al] P { x: 20 };
        if coin() { f.fatal("stop") } else { base +% kill[fr](h2) }
    } else {
        base
    }
}

//> outcome: value 18
//> trace:
