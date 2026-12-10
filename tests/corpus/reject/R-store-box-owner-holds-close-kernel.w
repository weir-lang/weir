// corpus.md §5.K.68 R-store-box-owner-holds-close-kernel ❌ R-Escape: an owner released where its block ends is judged at the block's closing `}`, on a line of its own, not at the tail
// As R-store-box-owner-holds-kernel, with the body's `}` on the line after its tail: the release of `a` at the body's end depends on the destroyed `b`, and weir reports it where the block ends (`end_scope`'s span). `weir kernel` writes the close line in the block's tail marker, where `KW.check`'s scope ends read it (decision 3770).
//~ ERROR R-Escape @12
//~ ERROR R-Escape @14
struct R: forget { f1: Int, f2: &Int }
fn pass(b: Box[_] R) -> Box[_] R { b }
fn main[al: Alloc]() -> Int {
    let x = 6;
    let a = arena[al]();
    let b = with a { pass(new[a.alloc] R { f2: &x, f1: 3 }) };
    b.f2 = &b.f1;
    destroy[a.free] b;
    0
}
