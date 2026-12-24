// corpus.md §5.D.1 R-with-region-param-unfixed ❌ W-Type (R-Home clauses 8 and 14): a handler's region parameter no capability or field fixes is the installer's ambient region, not a region of the installer that has its name
// `H` calls its region `r`, as `g` does; the same handler with `s` for `r` is refused alike. A-region-write-op-raw-and-handle's `g` hands its ambient region instead.
//~ ERROR W-Type @8
struct P: forget { n: Int }
effect E<B> { tail op w(q: B) -> Unit; }
handler H<r: region> for E<Ref[r] P> { tail w(q: Ref[r] P) { q.n = 1 } }
fn g<r: region>(q: Ref[r] P) -> Int {
    with h = H { h.w(q) };
    q.n
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { g(alloc_ref(a, P { n: 2 })) }
}
