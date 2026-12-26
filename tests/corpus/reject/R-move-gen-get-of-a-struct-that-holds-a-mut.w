// corpus.md §5.K.208 R-move-gen-get-of-a-struct-that-holds-a-mut ❌ W-Move: `gen_get` copies the node out, and a `C` holds an `&mut`, which is moved, not copied
// Found by breaking the self-hosted check: with a mutant of `copied` (place.weir) it told otherwise, and no other case showed it.
//~ ERROR W-Move @11
//~ UNCHECKED violation object-liveness
struct C: forget { r: &mut Int }
handler CP for Panic { raise panic(m: Str) { 0 } }
fn main[al: Alloc]() -> Int {
    let n = 0;
    let p = pool[al]();
    let g = gen_new(p, C { r: &mut n });
    let v = with pa = CP { let c0: C = gen_get[pa](g); 0 };
    destroy p;
    v
}
