// corpus.md §5.K.80 R-finally-own-backing-release-shape ❌ R-Escape: R-finally-own-free-destroy-shape through an arena whose backing is the own capability: its release, after the borrow, runs the own `free` clause
// Found by the routes of decision 9740 (spikes/r9200-finallyfree/routes.py). An owner's release enters its backing with no point of its own (`enter_backings`), so it reached the own clauses' write by no route until `entry_check` applied it. Shape monitor.
//~ ERROR R-Escape @14
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
handler H[up: Alloc](mut e: Opt) for Alloc region up shared {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(p: Mem[_]) { self.e = Empty; up.free(p) }
    tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) }
    finally[c] {
        let a = arena[c]();
        with a { let r = new[a.alloc] (5); destroy r; };
        match &self.e {
            Full(p) => { destroy a; let v = *p; () },
            Empty => { destroy a; () }
        }
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](Full(4)) { () } }
