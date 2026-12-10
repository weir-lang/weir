handler Refuse[up: Alloc] for Alloc shared region up { fallible alloc(l: Layout) { abort(()) } tail free(p: Mem[_]) { discard p } tail resize(p: &mut Mem[_], l: Layout) { () } }
effect Ys { linear op yld(x: Int) -> Unit; }
handler Sum(mut acc: Int) for Ys { linear yld(x: Int) cont k { self.acc = self.acc +% x; resume k(()) } }
handler Twice[al: Alloc] for Ys { linear yld(x: Int) cont k { resume k(()); () } }
fn main[al: Alloc, fr: Free]() -> Unit {
    with r = Refuse[al] { with g = Twice[r] { g.yld(1) } };
    let f = dyn[al] fn[g: Ys, a: Alloc] |x: Int| -> Unit { g.yld(x) };
    with r = Refuse[al] { with g = Sum(0) { f[g, r](1) } };
    destroy f
}
