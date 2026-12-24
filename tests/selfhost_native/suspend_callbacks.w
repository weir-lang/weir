// One op of a clause that suspends handed two literals, one with captures, each performed twice.
effect O { once op go(f: fn(Int) -> Int) -> Int; }
handler P[al: Alloc](mut n: Int) for O { once go(f: fn(Int) -> Int) cont k { self.n = f(self.n) on_abort { cancel k }; let r = resume k(self.n); r +% 1 } }
fn twice[p: O](f: fn(Int) -> Int) -> Int { let a = p.go(f); a +% p.go(f) }
fn main[al: Alloc]() -> Int {
    let z = 3;
    with p = P[al](1) { twice[p](|x: Int| -> Int { x +% z }) *% 100 +% twice[p](|x: Int| -> Int { x *% 2 }) }
}
