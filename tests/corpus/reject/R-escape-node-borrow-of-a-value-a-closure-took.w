// corpus.md §5.K.208 R-escape-node-borrow-of-a-value-a-closure-took ❌ R-Escape: `b2f` takes `w`, with the pool it owns, and gives it back: what was borrowed of `w` before is not good after the move
// Found by breaking the self-hosted check: with a mutant of `is_taken` (escape.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Escape @15
//~ UNCHECKED outcome
struct P: forget copy { x: Int, q: &Int }
struct WA: destruct { r: Gen[home] P, a: Pool }
fn main[pn: Panic portable, al: Alloc]() -> Int {
    let z = 1; let hy = new[al] (6);
    let a0 = arena[al]();
    with a0 {
        let a = pool[a0.alloc]();
        let r = gen_new(a, P { x: 2, q: &z });
        let w = WA { r: r, a: a };
 (*[pn] w.r).q = &*hy;
        let b2f = |b2p: WA[a]| -> WA[a] { b2p }; let b2 = b2f(w);
        destroy b2;
        destroy hy;}; 0}
