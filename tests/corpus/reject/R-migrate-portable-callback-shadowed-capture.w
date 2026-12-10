// corpus.md §5.K.13 R-migrate-portable-callback-shadowed-capture ❌ R-Migrate: a `portable` callback's closure calls `f`, which captured `G`'s `g` before `with g = K` rebound the name: `run` may run it on the strand it moved, and `G` is given `h`, whose `put` takes an `Rc` (decision 13692; review probe n8-portable-cb-shadowed.w)

//~ ERROR R-Migrate @13
//~ UNCHECKED violation migration
effect E { once op put(x: Rc[heap] Int) -> Int; }
handler H[fr: Free[heap]] for E { once put(x: Rc[heap] Int) cont k { let v = *x; destroy x; resume k(v) } }
effect F { once op f() -> Int; }
handler G[h: E, al: Alloc[heap]] for F shared { once f() cont k { let v = h.put(rc[al](1)) on_abort { cancel k }; resume k(v) } }
effect N { tail op n() -> Int; }
handler K for N shared { tail n() { 1 } }
fn run[io: Io](c: fn() -> Int portable) -> Int { io.readable(); c() }
fn main[al: Alloc, fr: Free[heap]]() -> Int {
    with h = H[fr] { with io = WorkStealing { with g = G[h, al] { let f = || -> Int { g.f() }; with g = K { run[io](|| -> Int { f() }) +% g.n() } } } }
}
