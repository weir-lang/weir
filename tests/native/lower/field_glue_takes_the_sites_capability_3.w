// A struct glue's fields' glue takes its capabilities as the destroy site resolves them (the
// interpreter's `DropCaps::Site`), not from the `drop` block's own.
// Replaces tests/native.rs `field_glue_takes_the_sites_capability`.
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
struct D: destruct { u: Box[home] U[home] } drop[ah: Alloc[heap]] { let t = new[ah] (9); destroy t; event("D") }
struct E: destruct { b: Box[home] B[home] } drop[ah: Alloc[home]] { let t = new[ah] (9); destroy t; event("E") }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a { with tl = TL[al] { with tr = TR[a.alloc] {
        let x: E[heap] = E { b: new[tl] B { c: new[tl] (1) } };
        destroy x; 0
    } } }
}

//> outcome: value 0
//> trace: L+, L+, L+, L-, E, L+, L-, B, L-, L-
