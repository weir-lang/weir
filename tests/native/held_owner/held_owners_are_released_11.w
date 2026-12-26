// Replaces tests/native/held_owner.rs `held_owners_are_released_as_interpreted`.
handler Bk[up: Alloc](n: Str) for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { event(self.n); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Ex { raise op boom() -> !; }
handler Catch for Ex { raise boom() { 7 } }
struct Q: forget copy { x: Int }
struct Op: forget { a: Arena, n: Int }
struct Own: forget { a: Arena, h: Option<Ref[home] Q> }
struct Nest: forget { o: Op, p: Option<Op>, m: Mutex[Arena] }
struct Lin: linear { a: Arena }
enum En: forget { One(Int, Arena), Pair(Arena, Arena), Zero }
effect E { tail op e() -> Int; }
handler K(o: Op) for E { tail e() { self.o.n } }
handler KF(o: Op) for E { tail e() { self.o.n } finally { if coin() { let x = self.o; event("moved") } else { event("kept") } } }
fn mk[b: Alloc]() -> Arena { let a = arena[b](); let r = alloc_ref(a, Q { x: 1 }); a }
fn eat(o: Op) -> Int { o.n }
fn early(o: Op) -> Int { if coin() { return 1 } else { () }; 2 }
fn two(o: Op, n: Int) -> Int { event("two"); n }
fn gen<X: forget>(x: X) -> Int { destroy x; 1 }
fn ident<X>(x: X) -> X { x }
fn main[al: Alloc]() -> Int { with p = Bk[al]("p") { with q = Bk[al]("q") { with c = Catch { let o = Op { a: mk[p](), n: 1 }; let r = Op { a: mk[q](), n: 1 }; if coin() { c.boom() } else { () }; event("end"); 1 } } } }

//> outcome: value 1
//> trace: end, q, p
