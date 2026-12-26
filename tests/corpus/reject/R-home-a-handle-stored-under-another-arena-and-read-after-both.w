// corpus.md §5.K.208 R-home-a-handle-stored-under-another-arena-and-read-after-both ❌ R-Home, R-Escape, W-Move: `put` stores a `Ref` of `b` in an `L` that `a` is the home of; `l` is destroyed and read after it
// Found by breaking the self-hosted check: with a mutant of `is_plain` (loan.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Home @13
//~ ERROR W-Move @15
//~ ERROR R-Escape @16
//~ UNCHECKED violation object-liveness
struct L: forget { to: Ref[home] Int }
fn put(a: Arena, l: &mut L[a]) -> Arena { l.to = alloc_ref(a, 5); a }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = arena[al]();
    let l = L { to: alloc_ref(a, 1) };
    let c = put(b, &mut l);
    destroy l;
    *l.to
}
