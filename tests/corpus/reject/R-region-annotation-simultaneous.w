// corpus.md §5.L.4 R-region-annotation-simultaneous ❌ W-Type

// In `let z: Ref[a] Ref[b] Int = y`, `a` names the first `b`'s region and `b` the second's; `y : Ref[b#n] Ref[b#n] Int` does not match. `a` names the first `b`'s region and `b` the second's; resolving them one at a time made `Ref[a]` read as the second `b`'s.
//~ ERROR W-Type @11
fn main[al: Alloc]() -> Int {
    let b = arena[al]();
    let a = b;
    let b = arena[al]();
    let x = alloc_ref(b, 5);
    let y = alloc_ref(b, x);
    let z: Ref[a] Ref[b] Int = y;
    **z
}
//| let b = arena(); let a = b; let b = arena(); let x = alloc_ref(b, 5); let y = alloc_ref(b, x);
//| let z: Ref[a] Ref[b] Int = y;
//~ UNCHECKED violation region-identity
