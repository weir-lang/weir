// corpus.md §5.K.184 R-store-closure-answer-handed ❌ R-Store, W-ClosureBorrow: a closure handed on stores into what a field borrows a borrow read out of a `resume` value
//~ ERROR R-Store @9
//~ ERROR W-ClosureBorrow @9
// What a `resume` value borrows stands for all it reaches (R-Store clause 11), in a closure as in its clause: `*v` is typed `&Int` and reaches `y` all the same. Typed as one position there, the store was dropped and the literal handed on.
//~ UNCHECKED violation borrow-liveness
effect E { linear op go() -> Unit; }
fn ap(f: fn() -> Unit) -> Unit { f() }
handler H[al: Alloc](mut r: &mut &Int) for E {
    linear go() cont k { let v: & &Int = resume k(()); let g = *v; ap(|| -> Unit { let m = &mut *self.r; *m = g; }); v }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let p = &z;
    { let y = 5; let q = &y; let o = with h = H[al](&mut p) { h.go(); &q }; **o };
    *p
}
