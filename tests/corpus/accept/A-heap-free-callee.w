// corpus.md §5.D.1 A-heap-free-callee ✅ R-DropRow
// A callee declaring `[a: Alloc[heap], f: Free[heap]]` allocates and destroys a `Box[heap] N` while also taking a `Box[r] N` in a separate region parameter `r` (value 9).
//~ OUTCOME value 9
struct N: forget { x: Int }
fn work<r: region>[a: Alloc[heap], f: Free[heap], fr: Free[r]](x: Box[r] N) -> Int {
    let h: Box[heap] N = new[a] N { x: 4 };
    let v = x.x +% h.x;
    destroy x;
    destroy h;
    v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let s = arena[al]();
    let x = with s { new[s.alloc] N { x: 5 } };
    work[al, fr, s.free](x)
}
