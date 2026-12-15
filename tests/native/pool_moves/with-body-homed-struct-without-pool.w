// A `with` body binding a struct homed in an outer pool that holds a handle and an array but not the pool, while a closure made outside the body reads that pool: nothing moves the pool, so `weir build` keeps it inside the slice (only a field that may hold the home's owner relocates it, `home_owner_field`).
struct N: forget copy { v: Int }
struct L: forget copy { g: Gen[home] N, xs: Array[2] Int }
effect Nop { tail op nop() -> Int; }
handler Z() for Nop { tail nop() { 0 } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 1 });
    let f = || -> Int { gen_get[pn](g).v };
    let y = with z = Z() { let l = L { g: gen_new(p, N { v: 2 }), xs: [3, 4] }; let x = f(); x +% gen_get[pn](l.g).v };
    destroy p;
    y
}
