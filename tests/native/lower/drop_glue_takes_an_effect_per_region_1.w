// One value's glue can need two capabilities of an effect serving different regions.
// Replaces tests/native.rs `drop_glue_takes_an_effect_per_region`.
handler TL[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("L+"); up.alloc(l) }
    tail free(m: Mem[_]) { event("L-"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
handler TR[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { event("R+"); up.alloc(l) }
    tail free(m: Mem[_]) { event("R-"); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
struct B: destruct { c: Box[home] Int } drop[al: Alloc[home]] { let t = new[al] (7); destroy t; event("B") }
struct U: destruct { c: Box[home] Int } drop[al: Alloc] { let t = new[al] (7); destroy t; event("U") }
struct A: destruct { b: Box[home] B[home] }
struct Three<T, V, W>: destruct { x: T, y: V, u: W }
fn k<r: region>[al: Alloc[heap], ar: Alloc[r], fr: Free[heap]](t: Three<A[heap], A[r], U[heap]>, bx: Box[heap] Int) -> Int {
    destroy t;
    destroy[fr] bx;
    0
}
fn main[al: Alloc, fr: Free]() -> Int {
    let a = arena[al]();
    with a { with tl = TL[al] { with tr = TR[a.alloc] {
        let y: A[a] = A { b: new[tr] B { c: new[tr] (2) } };
        let x: A[heap] = A { b: new[tl] B { c: new[tl] (1) } };
        let u: U[heap] = U { c: new[tl] (3) };
        k[tl, tr, fr](Three<A[heap], A[a], U[heap]> { x: x, y: y, u: u }, new[tl] (9))
    } } }
}

//> outcome: value 0
//> trace: R+, R+, L+, L+, L+, L+, L+, L-, B, R+, B, R+, U
