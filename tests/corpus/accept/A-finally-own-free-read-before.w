// corpus.md §5.K.80 A-finally-own-free-read-before ✅ R-ShapeStable: R-finally-own-free-destroy-shape's neighbour: `finally` reads `*p` before `destroy[c] b`, whose reclaim replaces `self.e`
// Value `()`.
//~ OUTCOME value ()
enum Opt: forget copy { Full(Int), Empty }
struct K: forget copy { n: Int }
handler H[up: Alloc](mut e: Opt) for Free region up shared {
    tail free(p: Mem[_]) { self.e = Empty; up.free(p) }
    finally[c] {
        match &self.e {
            Full(p) => { let v = *p; let b = new[up] K { n: 5 }; destroy[c] b; () },
            Empty => ()
        }
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](Full(4)) { () } }
