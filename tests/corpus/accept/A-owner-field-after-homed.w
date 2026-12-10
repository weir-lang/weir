// corpus.md §5.L.4 A-owner-field-after-homed ✅ R-owner-field-before-homed's neighbour: the owner field declared after the homed field
// Decision 2904. `b` and `w` are destroyed before `a` and `nodes` release `home` (value 3). Natively `Watcher`'s glue reads `g` through `WR`'s `nodes`, the pool owning its home (decision 3001).
//~ OUTCOME value 3
struct P: forget { x: Int }
struct Node: forget copy { key: Int }
struct Watcher: destruct { g: Gen[home] Node } drop[pn: Panic] { let v = (*[pn] self.g).key; event("w") }
struct WA: destruct { b: Box[home] P, a: Arena }
struct WR: destruct { w: Watcher[home], nodes: Pool }
fn arena_box[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let w = WA { b: b, a: a };
    destroy w;
    1
}
fn reader[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 3 });
    let c = WR { w: Watcher { g: g }, nodes: q };
    destroy[pn] c;
    2
}
fn main[al: Alloc, pn: Panic]() -> Int { arena_box[al]() +% reader[al, pn]() }
