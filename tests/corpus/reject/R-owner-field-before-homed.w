// corpus.md §5.L.4 R-owner-field-before-homed ❌ R-Escape: an owned struct's owner field declared before a field whose destruction frees in `home` or runs glue reading it, or a glue body releasing the owner field and leaving such fields
// Decision 2904 (hole). Fields are destroyed after the glue's body in declaration order, so the owner releases `home` before the later field's box, `Rc`, nested homed struct or `Gen` reader is destroyed; since decision 3020 each destruction is a use of the field where it runs, after the owner field's release (R-Escape clause 7), so R-Escape (R-Owner before it) at the field declaration (no `drop` body, or one leaving the fields) or at the glue body releasing the owner. Shapes: arena, pool, glue reader, `Tracked` with an `Rc`, nested homed struct, a user glue leaving the fields, glue bodies releasing the owner first. Unchecked, the region is released with the box live (region-liveness monitor; the reader and `Rc` shapes trip it or object-liveness).
//~ ERROR R-Escape @16
//~ ERROR R-Escape @17
//~ ERROR R-Escape @18
//~ ERROR R-Escape @19
//~ ERROR R-Escape @20
//~ ERROR R-Escape @21
//~ ERROR R-Escape @22
//~ ERROR R-Escape @23
//~ UNCHECKED violation region-liveness
struct P: forget { x: Int }
struct Node: forget copy { key: Int }
struct Watcher: destruct { g: Gen[home] Node } drop[pn: Panic] { let v = (*[pn] self.g).key; event("w") }
struct In: destruct { b: Box[home] P }
struct WA: destruct { a: Arena, b: Box[home] P }
struct WP: destruct { q: Pool, b: Box[home] P }
struct WR: destruct { nodes: Pool, w: Watcher[home] }
struct WT: destruct { t: Tracked, r: Rc[home] P }
struct WN: destruct { q: Pool, i: In[home] }
struct WU: destruct { q: Pool, b: Box[home] P } drop { event("u") }
struct GB: destruct { b: Box[home] P, q: Pool } drop { let q = self.q; destroy q }
struct GR: destruct { w: Watcher[home], nodes: Pool } drop { let p = self.nodes; destroy p }
fn arena_box[al: Alloc]() -> Int {
    let a = arena[al]();
    let b = with a { new[a.alloc] P { x: 1 } };
    let w = WA { b: b, a: a };
    destroy w;
    1
}
fn pool_box[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    let w = WP { b: b, q: q };
    destroy w;
    1
}
fn reader[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 3 });
    let c = WR { w: Watcher { g: g }, nodes: q };
    destroy[pn] c;
    1
}
fn tracked_rc[al: Alloc]() -> Int {
    let t = tracked_arena[al]();
    let r = with t { rc[t.alloc](P { x: 1 }) };
    let w = WT { r: r, t: t };
    destroy w;
    1
}
fn nested[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    let w = WN { i: In { b: b }, q: q };
    destroy w;
    1
}
fn user_glue[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    let w = WU { b: b, q: q };
    destroy w;
    1
}
fn glue_box[al: Alloc]() -> Int {
    let q = pool[al]();
    let b = with q { new[q.alloc] P { x: 1 } };
    let w = GB { b: b, q: q };
    destroy w;
    1
}
fn glue_reader[al: Alloc, pn: Panic]() -> Int {
    let q = pool[al]();
    let g = gen_new(q, Node { key: 3 });
    let c = GR { w: Watcher { g: g }, nodes: q };
    destroy[pn] c;
    1
}
fn main[al: Alloc, pn: Panic]() -> Int {
    arena_box[al]() +% pool_box[al]() +% reader[al, pn]() +% tracked_rc[al]() +% nested[al]() +% user_glue[al]() +% glue_box[al]() +% glue_reader[al, pn]()
}
