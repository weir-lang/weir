// corpus.md §5.K.80 R-finally-own-free-unbox-shape ❌ R-Escape: R-finally-own-free-destroy-shape through `unbox[c](b)`, whose release of the block runs the own `free` clause; the payload moved out is the borrow `p` itself
// Found by mutation (decision 9740, stream MutCheck's record 9695). `unbox` releases its block through `check_release` as `destroy` does, so the same entry reaches the own clauses' write: `q`, the payload `p` moved back out, borrows into a dead `Full`. Shape monitor.
//~ ERROR R-Escape @9
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
handler H[up: Alloc](mut e: Opt) for Free region up shared {
    tail free(p: Mem[_]) { self.e = Empty; up.free(p) }
    finally[c] {
        match &self.e { Full(p) => { let b = new[up] (p); let q = unbox[c](b); let v = *q; () }, Empty => () }
    }
}
fn main[al: Alloc]() -> Unit { with h = H[al](Full(4)) { () } }
