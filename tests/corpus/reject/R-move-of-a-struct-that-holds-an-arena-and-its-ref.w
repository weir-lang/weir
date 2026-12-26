// corpus.md §5.K.208 R-move-of-a-struct-that-holds-an-arena-and-its-ref ❌ W-Move: `w.r` is read after `w` was destroyed
// Found by breaking the self-hosted check: with a mutant of `beside` (nodes.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
struct P: forget copy { x: Int }
struct WA: destruct { r: Ref[home] P, a: Arena }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 2 });
    let w = WA { r: r, a: a };
    destroy w;
    let m = w.r.x;
    m
}
