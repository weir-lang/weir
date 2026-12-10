// corpus.md §5.L.4 A-region-annotation-simultaneous ✅ W-Type

// `Ref[b] Ref[a] Int` with the same bindings resolves both names at once. `a` names the first `b`'s region and `b` the second's, resolved at once.
fn main[al: Alloc]() -> Int {
    let b = arena[al]();
    let a = b;
    let b = arena[al]();
    let x = alloc_ref(a, 5);
    let y = alloc_ref(b, x);
    let z: Ref[b] Ref[a] Int = y;
    **z
}
