// corpus.md §5.C R-dyn-own-cap-shield-cancel ❌ W-ExplicitDrop: as R-closure-own-cap-shield-cancel, a boxed closure written inside `shield` and called outside it under a cancelling handler
// The box's `i` is supplied at its call, by `Cancel`, outside the shield (explicit-drop monitor; hole at 78b8c69d, decision 1023).
//~ ERROR W-ExplicitDrop @8
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
handler Cancel[al: Alloc] for Io { once readable() cont k { cancel k; 0 } }
fn main[al: Alloc, fr: Free]() -> Int {
    let b = shield { dyn[al] fn[i: Io, a2: Alloc] || -> Int { let g = Guard {}; i.readable(); destroy g; 2 } };
    let n = with l = Cancel[al] { b[l, al]() };
    destroy b;
    n
}
