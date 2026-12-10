// route: hand: a `Pool` an op hands out of the state by value in an `Option`, released in a limited function (R-HandOut)
extern "C" fn poke(a: Int) -> Int { a }
struct S: forget { v: Int }
handler Spin[up: Alloc] for Alloc region up { tail alloc(l: Layout) { up.alloc(l) } tail free(m: Mem[_]) { poke(2); up.free(m) } tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) } }
effect Gp { tail op take() -> Option<Pool>; }
handler HP(mut p: Option<Pool>) for Gp { tail take() { replace(&mut self.p, None<Pool>()) } finally { let x = self.p; destroy x } }
limit soft = names only {Free, Gp} ground {heap, block};
fn rt[g: Gp]() -> Unit within soft { match g.take() { Some(p) => { destroy p }, None => () } }
fn main[al: Alloc]() -> Int {
    with s = Spin[al] {
        let a = pool[s]();
        with g = HP(Some<Pool>(a)) { rt[g]() }
    };
    1
}
