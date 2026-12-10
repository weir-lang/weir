// corpus.md §5.K.80 A-finally-other-free-borrow-held ✅ R-ShapeStable: R-finally-own-free-destroy-shape's neighbour: `destroy[up] b` reclaims through the outer allocator, which enters no clause of the own instance, so the payload borrow survives
// Value `()`.
//~ OUTCOME value ()
enum Opt: forget copy { Full(Int), Empty }
struct K: forget copy { n: Int }
handler H[up: Alloc](mut e: Opt) for Free region up shared {
    tail free(p: Mem[_]) { self.e = Empty; up.free(p) }
    finally[c] {
        match &self.e {
            Full(p) => { let b = new[up] K { n: 5 }; destroy[up] b; let v = *p; () },
            Empty => ()
        }
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](Full(4)) { () } }
