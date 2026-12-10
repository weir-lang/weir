// corpus.md §5.L.3 R-rc-abort-live-linear ❌ R-Edge

// `rc[a](v)` performs `a.alloc` (decision 399), so a `fallible` allocator is an A edge there: linear `l` is live and unguarded across it (linear monitor). The checker took no edge at `rc` until decision 448.
//~ ERROR R-Edge @11
//~ UNCHECKED violation linear
struct L: linear { n: Int }
handler Pool[up: Alloc] for Alloc region up { fallible alloc(l: Layout) { if coin() { abort(()) } else { up.alloc(l) } } tail free(p: Mem[_]) { up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[alloc: Alloc]() -> Unit {
    with a = Pool[alloc] {
        let l = L { n: 1 };
        let c = rc[a](5);
        destroy c;
        discard l
    }
}
