// corpus.md §5.K.80 A-finally-own-free-no-mut ✅ R-ShapeStable: R-finally-own-free-destroy-shape with no `mut` field: the own `free` clause writes no state, so the payload borrow survives the reclaim
// Read from the declaration (design Principle 5), as for a perform (A-finally-own-op-no-mut). Value `()`.
//~ OUTCOME value ()
enum Opt: forget copy { Full(Int), Empty }
struct K: forget copy { n: Int }
handler H[up: Alloc](e: Opt) for Free region up shared {
    tail free(p: Mem[_]) { up.free(p) }
    finally[c] {
        match &self.e {
            Full(p) => { let b = new[up] K { n: 5 }; destroy[c] b; let v = *p; () },
            Empty => ()
        }
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](Full(4)) { () } }
