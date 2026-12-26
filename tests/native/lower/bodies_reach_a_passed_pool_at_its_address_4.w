// A closure, a `with` body and a `dyn` literal made in `f` reach the pool of the region `f` is
// passed one for (`r` of its `&Gen[r] S`) at the pool's own address, which a closure's
// environment and a `with` body's parameters carry and a `dyn` call passes per region position
// of its signature.
// Replaces tests/native.rs `bodies_reach_a_passed_pool_at_its_address`.
struct S: forget copy { v: Int }
effect T { tail op tick() -> Int; }
handler K for T { tail tick() { 1 } }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f<r: region>[al: Alloc, fr: Free, pn: Panic](h: &Gen[r] S) -> Int { let d = dyn[al] mut fn[p: Panic] |x: &Gen[r] S| -> Int { (*[p] *x).v = 4; 1 };
    let rd = &mut d;
    let z = rd[pn](h);
    destroy[fr] d;
    z +% (*[pn] *h).v }
fn main[al: Alloc, fr: Free, pn: Panic]() -> Int {
    let pl = pool[al]();
    let b = gen_new(pl, S { v: 2 });
    let v = f[al, fr, pn](&b);
    destroy pl;
    v
}

//> outcome: value 5
//> trace:
