// corpus.md §5.O.3 A-owned-struct-arena-ref-home-kernel ✅ R-Home: an arena moved into an owned struct beside a `Ref[home]` field gives the literal its region as home, so `w.r.x` reads through it (value 3)
// R-Home clause 15: the owner field owns the struct's home, the arena's region, which `r` points into. Decision 6810: `weir kernel` keeps an owned struct outside Kernel W, whose `KW.check` gives a literal no home from the owner moved into it (W-Type there, then R-Escape); before it this program was inside and `kw` rejected what weir accepts (decision 6650's spike, model-owned-arena).
//~ OUTCOME value 3
// --- shared setup ---
struct P: forget copy { x: Int }
struct WA: destruct { r: Ref[home] P, a: Arena }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let r = alloc_ref(a, P { x: 2 });
    let n = with a { 1 };
    let w = WA { r: r, a: a };
    let m = w.r.x;
    destroy w;
    n +% m
}
