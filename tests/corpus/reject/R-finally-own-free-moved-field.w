// corpus.md §5.K.1 R-finally-own-free-moved-field ❌ W-Move: `finally` moves `self.l` out, then `destroy[c] b` reclaims a box through the own capability, whose `free` clause reads `self.l`
// Found by the routes of decision 9740: the other half of entering the own clauses from `finally` (decision 34), missed by the same route as the write: the reclaim's entry beside the glue reached no re-entry check. Object-liveness monitor.
//~ ERROR W-Move @10
//~ UNCHECKED violation object-liveness
struct L: linear { n: Int }
struct K: forget copy { n: Int }
handler H[up: Alloc](l: L) for Free region up shared {
    tail free(p: Mem[_]) { let n = self.l.n; up.free(p) }
    finally[c] {
        let x = self.l; let b = new[up] K { n: 5 }; destroy[c] b; discard x
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](L { n: 1 }) { () } }
