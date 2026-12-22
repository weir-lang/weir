// corpus.md §5.G A-dyn-callee-argument-uses ✅ R-Dyn: clause 10, an argument may call the box it is an argument to, `mut` or not, and give the name of the borrow the call goes through another value: the box the call found stays
//~ OUTCOME value 65
fn main[al: Alloc, f: Free]() -> Int {
    let c = 0;
    let g = dyn[al] |x: Int| -> Int { x +% 10 };
    let m = dyn[al] mut |x: Int| -> Int { c = c +% x; c };
    let h = dyn[al] |x: Int| -> Int { x +% 20 };
    let r = &g;
    let w = &mut m;
    let a = g(g(1)) +% w(w(1));
    let b = r({ r = &h; 1 }) +% r(11);
    destroy g;
    destroy m;
    destroy h;
    a +% b
}
