// A handle of a node given back, by each op that takes one, before and after its slot is used again:
// the value about to be stored is destroyed, and the slot's new node is not touched.
struct D: destruct { v: Int } drop { if self.v == 1 { event("one") } else { event("two") } }
handler C for Panic { raise panic(m: Str) { event(m) } }
fn main[al: Alloc, pn: Panic]() -> Int {
    let p = pool[al]();
    let g = gen_new(p, D { v: 1 });
    let d = gen_free[pn](p, g);
    destroy d;
    with c = C { let o = gen_set[c](g, D { v: 2 }); destroy o };
    with c = C { (*[c] g).v = 3 };
    with c = C { let v = (*[c] g).v; if v == 1 { event("read") } else { () } };
    with c = C { let o = gen_free[c](p, g); destroy o };
    let h = gen_new(p, D { v: 1 });
    with c = C { let v = (*[c] g).v; if v == 1 { event("read") } else { () } };
    with c = C { let v = (*[c] h).v; if v == 1 { event("read") } else { () } };
    let l = if gen_live(p, g) { 1 } else if gen_live(p, h) { 2 } else { 3 };
    destroy p;
    l
}
