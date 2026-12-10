// corpus.md §5.K.14 A-tracked-owners-per-function ✅ Two functions' tracked arenas release only what each stores: `f`'s needs `Lg` for a `D`, `g`'s stores an `Int` (trace `log`)

// The native lowering numbered region identities per function, so `f`'s and `g`'s `tracked_arena` shared one release list and `g` left the native slice for want of an `Lg` (tests/native.rs builds every accept case outside `OUTSIDE_SLICE`).
//~ OUTCOME value 3
//~ TRACE log
effect Lg { tail op log() -> Unit; }
handler L for Lg { tail log() { event("log") } }
struct D: destruct { x: Int } drop[l: Lg] { l.log() }
fn f[l: Lg, al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, D { x: 1 });
    destroy t;
    1
}
fn g[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = alloc_ref(t, 5);
    destroy t;
    2
}
fn main[al: Alloc]() -> Int {
    let a = with l = L { f[l, al]() };
    a +% g[al]()
}
