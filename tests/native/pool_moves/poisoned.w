// Makes a handle, reads it, makes another, destroys the pool.
// Replaces tests/native/pool_moves.rs `POISONED`.
struct N: forget copy { v: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, N { v: 7 });
    let x = gen_get[pn](g).v;
    let h = gen_new(p, N { v: 1 });
    destroy p;
    x
}

//> outcome: value 7
//> trace:
