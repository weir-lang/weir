// corpus.md §5.C A-closure-alloc-cap-supplied ✅ R-Home: a closure's `Alloc` or `Free` parameter is what each call supplies, a user handler, an arena's or the root's, even where the closure binds the region itself
// `handle` is called with a tracing handler over the heap, an arena's `alloc` and the root's: the first allocates and frees through `Trace`'s clauses; `k` frees one box through `MyFree` and one through the root's (decision 1024; natively the user handlers were skipped and the root's or an arena's call crashed before).
//~ OUTCOME value 24
//~ TRACE alloc, free, free
struct Reply: destruct { code: Int }
struct P: forget { x: Int }
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("alloc"); up.alloc(l) }
    tail free(m: Mem[_]) { event("free"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { event("resize"); up.resize(m, l) }
}
handler MyFree[up: Free] for Free region up { tail free(p: Mem[_]) { event("free"); up.free(p) } }
fn serve[al: Alloc](handle: for<r: region> fn[a: Alloc[r]]() -> Int) -> Int {
    let x = with t = Trace[al] { handle[t]() };
    let frame = arena[al]();
    let y = with frame { handle[frame.alloc]() };
    x +% y +% handle[al]()
}
fn main[al: Alloc, fr: Free]() -> Int {
    let n = serve[al](for<r: region>[a: Alloc[r]] || -> Int { let b = new[a] Reply { code: 7 }; let c = b.code; destroy[a] b; c });
    let k = fn[f: Free] |b: Box[_] P| -> Int { let x = b.x; destroy[f] b; x };
    let b1 = new[al] P { x: 1 };
    let b2 = new[al] P { x: 2 };
    let u = with m = MyFree[fr] { k[m](b1) };
    n +% u +% k[fr](b2)
}
