// corpus.md §5.K.155 R-pool-payload-owner-release ❌ R-HandOut, R-Escape, R-Loan, R-Bound, R-Store: a pool (`gen_new`) or tracked arena (`alloc_ref`) stores a payload holding an arena without glue (`Option<Arena>`, a plain struct with an `Arena` field), and its release releases that arena through a backing that has ended, is borrowed, or was left on another thread
// Decision 2942 (hole). A pool's or tracked arena's release depended on its payloads' origins only when the payload needs drop or is a bare owner, so an arena inside an `Option` or a glue-less struct did not bring its backing into the owner; now a payload that may hold an owner does. Shapes: the backing's `with` ends before `destroy q` (pool and tracked, R-Escape), the backing's handler reads a state `r` borrows (R-Loan), a migration between the store and the release (R-Bound), a store into a pool whose owner is not bound here (R-Store). The base checker accepted every shape. Unchecked, the arena's release runs its backing's `free` after its `with` has ended (ambient monitor; alone, the loan shape trips receiver-loan and the migration shape trips migration).
//~ ERROR R-HandOut @19
//~ ERROR R-Escape @32
//~ ERROR R-Escape @35
//~ ERROR R-Escape @40
//~ ERROR R-Escape @41
//~ ERROR R-Loan @51
//~ ERROR R-Bound @62
//~ ERROR R-Store @66
//~ UNCHECKED violation ambient
struct W: destruct { a: Arena, n: Int }
handler Trace[up: Alloc] for Alloc region up {
    tail alloc(l: Layout) { up.alloc(l) }
    tail free(m: Mem[_]) { up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Peek { tail op peek() -> &Int; }
handler P(mut n: Int) for Peek { tail peek() { &self.n } }
handler Tr[up: Alloc, p: Peek] for Alloc region up {
    tail alloc(l: Layout) { let r = p.peek(); up.alloc(l) }
    tail free(m: Mem[_]) { let r = p.peek(); up.free(m) }
    tail resize(m: &mut Mem[_], l: Layout) { up.resize(m, l) }
}
effect Give { tail op give() -> Arena; }
handler G[c: Alloc] for Give { tail give() { let a = arena[c](); with a { let x = rc[a.alloc](5); destroy x; }; a } }
fn pool_option[al: Alloc]() -> Int {
    let q = pool[al]();
    with t = Trace[al] {
        let a = arena[t]();
        with a { let x = rc[a.alloc](5); destroy x; };
        let n = gen_new(q, Some<Arena>(a));
        ()
    };
    destroy q;
    0
}
fn tracked_struct[al: Alloc]() -> Int {
    let q = tracked_arena[al]();
    with t = Trace[al] { with g = G[t] { let r = alloc_ref(q, W { a: g.give(), n: 1 }); () } };
    destroy q;
    0
}
fn loan[al: Alloc]() -> Int {
    with p = P(1) { with t = Tr[al, p] {
        let q = pool[al]();
        let a = arena[t]();
        with a { let b = rc[a.alloc](5); destroy b };
        let n = gen_new(q, Some<Arena>(a));
        let r = p.peek();
        destroy q;
        *r
    } }
}
fn user[g: Give, al: Alloc]() -> Int {
    let q = pool[al]();
    let n = gen_new(q, W { a: g.give(), n: 1 });
    with io = WorkStealing { io.readable() };
    destroy q;
    0
}
fn moved[al: Alloc]() -> Int { with t = Trace[al] { with g = G[t] { user[g, al]() } } }
fn put[t: Alloc](q: &Pool) -> Int {
    let a = arena[t]();
    with a { let x = rc[a.alloc](5); destroy x; };
    let n = gen_new(*q, Some<Arena>(a));
    0
}
fn store[al: Alloc]() -> Int {
    let q = pool[al]();
    with t = Trace[al] { put[t](&q) };
    destroy q;
    0
}
fn main[al: Alloc]() -> Int {
    pool_option[al]() +% tracked_struct[al]() +% loan[al]() +% moved[al]() +% store[al]()
}
