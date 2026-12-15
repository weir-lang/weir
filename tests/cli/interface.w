// `tests/cli.rs`: `weir interface` prints `interface.iface`, and `--check` against it passes.
effect Lg { tail op log(m: Str) -> Unit; }
effect St { tail op peek() -> &Int; once op step() -> Unit; tail op bump() -> Unit; }
handler L for Lg { tail log(m: Str) { event(m) } }
handler Counter[l: Lg, al: Alloc](mut n: Int, z: Int) for St {
    tail peek() { &self.z }
    tail bump() { self.n = self.n +% 1 }
    once step() cont k { l.log("s"); let r = resume k(()); l.log("t"); r }
    finally { let m = self.n; l.log("f") }
}
handler Hop for Io shared strict { once readable() cont k { migrate(); resume k(()) } }
pub fn twice[l: Lg](f: fn() -> Unit) -> Unit { l.log("a"); f(); l.log("b") }
pub fn pause[l: Lg, io: Io migrates]() -> Unit { l.log("p"); io.readable() }
struct P: forget copy { x: Int }
pub fn fill<r: region>(a: &mut Arena[r]) -> Int { let h = alloc_ref(a, P { x: 4 }); h.x }
struct Cache: destruct { a: Arena, head: Option<Ref[home] P> } drop { let a = self.a; with a { let h = alloc_ref(a, P { x: 1 }); () } }
pub fn kill<r: region>(c: Cache[r]) -> Unit { destroy c }
fn helper[l: Lg]() -> Unit { l.log("h") }
pub fn nest[l: Lg inside(n)](n: &Int) -> Unit { l.log("n") }
fn main[al: Alloc]() -> Unit {
    with l = L { twice[l](|| -> Unit { helper[l]() }) };
    with l = L { with c = Counter[l, al](1, 0) { c.step(); let p = c.peek(); event("v") } };
    let n = 1;
    with l = L { nest[l](&n) }
}
