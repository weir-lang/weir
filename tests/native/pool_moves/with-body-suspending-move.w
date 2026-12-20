// A suspending handler's `with` body moving a pool into a struct that a closure made outside reads.
struct N: forget copy { v: Int }
struct S: destruct { q: Pool[home; N] }
effect Push { linear op yield(x: Int) -> Unit; }
handler Q(mut q: Queue[Unit, linear]) for Push {
    linear yield(x: Int) cont k { push(self.q, k); let j = pop(self.q); resume j(()) }
    finally { drop_empty(self.q) }
}
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 9 });
    let f = || -> Int { gen_get[pn](g).v };
    with y = Q(queue()) {
        let s = S { q: p };
        y.yield(1);
        for i in 0..100 { let h = gen_new(s.q, N { v: i }); };
        y.yield(2);
        let x = f();
        let t = s; destroy t;
        x
    }
}
