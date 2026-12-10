// corpus.md §5.D.1 A-region-param-result ✅ R-Home
// `alloc_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P` allocates in region `r` without an owner parameter and returns `Box[r] P` to a caller that destroys it with `r`'s `Free` capability (value 14).
//~ OUTCOME value 14
struct P: forget { x: Int }
fn alloc_in<r: region>[a: Alloc[r]](v: Int) -> Box[r] P { new[a] P { x: v } }
fn take_in<r: region>[f: Free[r]](b: Box[r] P) -> Int {
    let v = b.x;
    destroy b;
    v
}
fn main[al: Alloc, fr: Free]() -> Int {
    let s = arena[al]();
    let x = with s { alloc_in[s.alloc](5) };
    let y = alloc_in[al](9);
    take_in[s.free](x) +% take_in[fr](y)
}
