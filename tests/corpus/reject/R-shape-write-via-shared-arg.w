// corpus.md §5.T R-shape-write-via-shared-arg ❌ W-Type
// `clr` replaces `w.o`'s variant through its shared `&W` parameter, while `p` borrows the payload; a callee handed `&W` (no `&mut` reachable) was taken to write nothing (`writes_variant`), so storage behind `&` is read-only (decision 301).
//~ ERROR W-Type @7
//~ UNCHECKED violation shape
enum Opt: forget copy { Full(Int), Empty }
struct W: forget { o: Opt }
fn clr(w: &W) -> Unit { w.o = Empty }
fn main() -> Int {
    let w = W { o: Full(4) };
    match &w.o { Full(p) => { clr(&w); *p }, Empty => 0 }
}
