// corpus.md §5.K.54 R-closure-deref-cap-escape ❌ R-Escape: a closure that names a capability only in a checked dereference `*[c] g` depends on its instance, so it may not leave the `with`
// (kills `src/check/walk.rs:278:9: delete match arm ExprKind::Deref(_, caps) in names_in_block`) `(*[c] g).v` may run `c`'s clause on a stale handle; the closure names `c` there alone.
//~ ERROR R-Escape @10
//~ ERROR R-Escape @11
struct Node: forget copy { v: Int }
handler P[up: Panic] for Panic { raise panic(m: Str) { up.panic(m) } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let pl = pool[al]();
    let g = gen_new(pl, Node { v: 1 });
    let f = with c = P[pn] { || -> Int { (*[c] g).v } };
    let v = f();
    destroy pl;
    v
}
