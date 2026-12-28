// corpus.md §5.K.4 A-owned-struct-pool-places ✅ R-Home: a pool owned by a struct is found where the struct is: a handler's field, a box, an assigned box, a struct in an `Option`, and the variable a borrow named before a move
//~ OUTCOME value 30
// Native code read some of these at the header the move had left, "stale pool handle", or at a freed block (decision 16809).
struct N: forget copy { x: Int }
struct WP: destruct { r: Gen[home] N, p: Pool }
struct S1<T>: destruct { v: T, n: Int }
effect Gt { tail op get() -> Int; }
handler Hd[al: Alloc[heap], pn: Panic](x: WP) for Gt { tail get() { (*[pn] self.x.r).x } finally { let y = self.x; let n = (*[pn] y.r).x; destroy[al] y } }
fn id<T>(x: T) -> T { x }
fn field[al: Alloc[heap], pn: Panic]() -> Int { let p = pool[al](); let g = gen_new(p, N { x: 2 }); let w = WP { r: g, p: p }; with h = Hd[al, pn](w) { h.get() } }
fn grown[al: Alloc[heap], pn: Panic]() -> Int {
    let p = pool[al](); let g = gen_new(p, N { x: 3 }); let v = id<Box[heap] WP[p]>(new[al] (WP { r: g, p: p }));
    let i = 0; loop { if i == 300 { break } else { () }; i = i +% 1; let k = gen_new((*v).p, N { x: i }); () };
    let u = unbox[al](v); let n = (*[pn] u.r).x; let b = new[al] (u); let m = (*[pn] (*b).r).x; destroy[al] b; n +% m
}
fn assigned[al: Alloc[heap], pn: Panic]() -> Int {
    let p = pool[al](); let g = gen_new(p, N { x: 5 }); let b = new[al] (WP { r: g, p: p });
    b = id<Box[heap] WP[p]>(b); (*b).r = gen_new((*b).p, N { x: 6 }); let n = (*[pn] (*b).r).x; destroy[al] b; n
}
fn within<r: region>[pn: Panic](x: &Option<S1<WP[r]>>) -> Int { match &*x { Some(s) => (*[pn] (*s).v.r).x, None => 0 } }
fn nested[al: Alloc[heap], pn: Panic]() -> Int { let p = pool[al](); let g = gen_new(p, N { x: 8 }); let o = Some<S1<WP[p]>>(S1<WP[p]> { v: WP { r: g, p: p }, n: 1 }); let n = within[pn](&o); destroy[al] o; n }
fn borrowed[al: Alloc[heap], pn: Panic]() -> Int { let p = pool[al](); let g = gen_new(p, N { x: 4 }); let w = WP { r: g, p: p }; let z = &w; let n = (*[pn] (*z).r).x; let v = w; let m = (*[pn] v.r).x; destroy[al] v; n +% m }
fn main[al: Alloc, pn: Panic]() -> Int { field[al, pn]() +% grown[al, pn]() +% assigned[al, pn]() +% nested[al, pn]() +% borrowed[al, pn]() }
