// corpus.md §5.D.1 A-identity-closure-owner-brand ✅ a closure's by-value owner parameter written `Pool[_; N]` or `Arena[_]`, called with a new pool, a named one, a new arena and a pool over an arena's `Alloc`
// A closure's type forgets a by-value owner's brand (`fn(Pool[N]) -> Int`), so its call pairs none, and `region-identity` gives the brand a slot of its own (decision 13015; the review's g01–g14 fired there). Value 10.
//~ OUTCOME value 10
struct N: forget copy { v: Int }
struct Q: forget copy { x: Int }
fn main[al: Alloc, pn: Panic]() -> Int {
    let f = |o: Pool[_; N]| -> Int { let g = gen_new(o, N { v: 4 }); let n = gen_get[pn](g).v; destroy o; n };
    let p = pool[al]();
    let h = |o: Arena[_]| -> Int { let q = alloc_ref(o, Q { x: 5 }); let n = q.x; destroy o; n };
    let a = arena[al]();
    let m = with a { let k = |o: Pool[_; N]| -> Int { destroy o; 1 }; k(pool[a.alloc]()) };
    destroy a;
    f(pool[al]()) +% f(p) -% 4 +% h(arena[al]()) +% m
}
