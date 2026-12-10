// corpus.md §5.K.60 A-closure-recursive-arg-alloc-backing ✅ R-Owner: a closure literal handed to a recursive call of its own function, there a callback, allocates through its `Alloc[r]` parameter: the arena's backing runs at that activation's call
// The inner `serve` calls `route`, the closure literal its caller made, with `req.alloc` of its own arena: the arena takes a chunk from `al` while the closure runs (R-Owner clause 10). For the inner activation that is a callback call: the check enters the backing at `route[req.alloc](depth)`, and the closure's body points are the outer activation's, not this one's (decisions 721, 722, 740, 840). Trace `outer`, `inner`.
//~ OUTCOME value 1
//~ TRACE outer, inner
struct Blob: forget {
    n: Int,
}

fn serve[al: Alloc[heap]](route: for<r: region> fn[a: Alloc[r]](Int) -> Box[r] Blob, depth: Int) -> Int {
    let req = arena[al]();
    with req {
        let b = route[req.alloc](depth);
        let n = b.n;
        destroy b;
        if depth > 0 {
            n +% serve[al](for<r: region>[a: Alloc[r]] |x: Int| -> Box[r] Blob {
                event("inner");
                new[a] Blob { n: x }
            }, 0)
        } else {
            n
        }
    }
}

fn main[al: Alloc]() -> Int {
    serve[al](for<r: region>[a: Alloc[r]] |x: Int| -> Box[r] Blob {
        event("outer");
        new[a] Blob { n: x }
    }, 1)
}
