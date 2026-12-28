// corpus.md §5.K R-closure-borrow-stores-what-a-resume-answered ❌ W-ClosureBorrow: the closure stores in what the state borrows a borrow that the `resume` answered, read by a borrow of `g`
//~ ERROR W-ClosureBorrow @10
//~ UNCHECKED violation borrow-liveness
effect E { linear op go() -> Unit; }
fn ap(f: fn() -> Unit) -> Unit { f() }
handler H[al: Alloc](mut r: &mut &Int) for E {
    linear go() cont k {
        let v: & &Int = resume k(());
        let g = *v;
        ap(|| -> Unit { let m = &mut *self.r; let z = &mut g; *m = *z; });
        v
    }
}
fn main[al: Alloc]() -> Int {
    let z = 1;
    let p = &z;
    { let y = 5; let q = &y; let o = with h = H[al](&mut p) { h.go(); &q }; **o };
    *p
}
