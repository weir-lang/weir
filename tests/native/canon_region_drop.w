// A box a canonical handler's clause hands back is in the region its installation wrote
// (R-Canon clause 8), not the performer's ambient one: destroying a box an arena holds frees
// nothing, one in the heap frees it there. Native code read the op's result through the
// handler's own `Make<Box[_] V>`, so `destroy b` freed an arena's box on the heap (glibc:
// `double free or corruption (out)`, generated seed 2644) and left a heap box made where the
// ambient region is an arena's unfreed.
effect Make<X> { fallible op mk(n: Int) -> X row { Alloc }; }
effect Pass<X> { tail op pass(x: X) -> X row {}; }
struct V: forget { x: Int }
handler MakeBox[al: Alloc] for Make<Box[_] V> { fallible mk(n: Int) { new[al] V { x: n } } }
canon Make<Box[_] V> = MakeBox;
handler PassBox for Pass<Box[_] V> { tail pass(x: Box[_] V) { x } }
canon Pass<Box[_] V> = PassBox;

fn make[al: Alloc](n: Int) -> Box[_] V { new[al] V { x: n } }

fn take<r: region>[m: Make<Box[r] V>, f: Free[r]](n: Int) -> Int {
    let b = m.mk(n);
    let k = b.x;
    destroy b;
    k
}

// The generated program's shape: the box destroyed, then its arena.
fn arena_canon[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    let b = with ar { with m = canon Make<Box[ar] V>[ar.alloc] { m.mk(1) } };
    let n = b.x;
    destroy b;
    destroy ar;
    event("arena_canon");
    n
}

// The arena never destroyed: released at its scope's end.
fn arena_canon_kept[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    let n = with ar {
        with m = canon Make<Box[ar] V>[ar.alloc] {
            let b = m.mk(2);
            let n = b.x;
            destroy b;
            n
        }
    };
    event("arena_canon_kept");
    n
}

fn arena_fn[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    let b = with ar { make[ar.alloc](3) };
    let n = b.x;
    destroy b;
    destroy ar;
    event("arena_fn");
    n
}

fn arena_handler[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    let b = with ar { with m = MakeBox[ar.alloc] { m.mk(4) } };
    let n = b.x;
    destroy b;
    destroy ar;
    event("arena_handler");
    n
}

fn heap_canon[alloc: Alloc]() -> Int {
    let b = with m = canon Make<Box[_] V>[alloc] { m.mk(5) };
    let n = b.x;
    destroy b;
    event("heap_canon");
    n
}

// A canonical handler serving no region hands back the box it is given, in the installation's
// region.
fn arena_pass[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    let n = with ar {
        with p = canon Pass<Box[ar] V>[] {
            let b = p.pass(new[ar.alloc] V { x: 6 });
            let n = b.x;
            destroy b;
            n
        }
    };
    destroy ar;
    event("arena_pass");
    n
}

fn heap_pass[alloc: Alloc]() -> Int {
    let n = with p = canon Pass<Box[_] V>[] {
        let b = p.pass(new[alloc] V { x: 7 });
        let n = b.x;
        destroy b;
        n
    };
    event("heap_pass");
    n
}

// The canonical capability handed to a callee, which performs it in its own region's terms.
fn callee[alloc: Alloc]() -> Int {
    let ar = arena[alloc]();
    let k = with ar { with m = canon Make<Box[ar] V>[ar.alloc] { take[m, ar.alloc](8) } };
    destroy ar;
    let h = with m = canon Make<Box[_] V>[alloc] { take[m, alloc](9) };
    event("callee");
    k +% h
}

// A heap box made where the ambient region is an arena's: read in that region, it was never
// freed.
fn heap_under[al: Alloc, hp: Alloc[heap]]() -> Int {
    let t = new[al] V { x: 1 };
    destroy t;
    let b = with m = canon Make<Box[heap] V>[hp] { m.mk(10) };
    let n = b.x;
    destroy b;
    n
}

fn heap_in_arena[alloc: Alloc[heap]]() -> Int {
    let ar = arena[alloc]();
    let n = with ar { heap_under[ar.alloc, alloc]() };
    destroy ar;
    event("heap_in_arena");
    n
}

fn main[alloc: Alloc]() -> Int {
    let a = arena_canon[alloc]() +% arena_canon_kept[alloc]() +% arena_fn[alloc]();
    let b = arena_handler[alloc]() +% heap_canon[alloc]() +% arena_pass[alloc]();
    let c = heap_pass[alloc]() +% callee[alloc]() +% heap_in_arena[alloc]();
    a +% b +% c
}
