// A closure, a `with` body and a `dyn` literal made in `f` reach the pool of the region `f` is
// passed one for (`r` of its `&Gen[r] S`) at the pool's own address, which a closure's
// environment and a `with` body's parameters carry and a `dyn` call passes per region position
// of its signature.
// Replaces tests/native.rs `bodies_reach_a_passed_pool_at_its_address`.
struct S: forget copy { v: Int }
effect T { tail op tick() -> Int; }
handler K for T { tail tick() { 1 } }
fn run0(g: fn() -> Unit) -> Unit { g() }
fn f<r: region>[pn: Panic](h: &Gen[r] S) -> Int { run0(|| -> Unit { (*[pn] *h).v = (*[pn] *h).v +% 5; }); (*[pn] *h).v }
fn main[al: Alloc, pn: Panic]() -> Int {
    let pl = pool[al]();
    let b = gen_new(pl, S { v: 2 });
    let v = f[pn](&b);
    destroy pl;
    v
}

//> outcome: value 7
//> trace:
