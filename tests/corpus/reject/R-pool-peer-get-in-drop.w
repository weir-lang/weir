// corpus.md §5.D.1 R-pool-peer-get-in-drop ❌ R-GenCheck
// Releasing a `Pool` owner runs the drop glue of remaining live nodes in reverse allocation order, so a node whose drop glue performs `get⟨p⟩` (via `gen_set[pn]` on a peer `Gen[home] Leaf`) could touch a peer node already destroyed by release; `gen_new` rejects it as R-GenCheck (`UNCHECKED violation object-liveness`).
//~ ERROR R-GenCheck @27
//~ ERROR R-GenCheck @28
//~ ERROR R-GenCheck @30
//~ ERROR R-GenCheck @39
//~ UNCHECKED violation object-liveness
struct Leaf: destruct { name: Str } drop { event("leaf") }
fn touch_peer[pn: Panic](g: Gen[_] Leaf) -> Unit {
    let old = gen_set[pn](g, Leaf { name: "x" });
    event(old.name);
    destroy old
}
struct Watcher: destruct { peer: Gen[home] Leaf } drop[pn: Panic] {
    let old = gen_set[pn](self.peer, Leaf { name: "x" });
    event(old.name);
    destroy old
}
struct WWrap: destruct { w: Watcher[home] }
struct Indirect: destruct { peer: Gen[home] Leaf } drop[pn: Panic] {
    touch_peer[pn](self.peer)
}
fn bad_indirect[al: Alloc, pn: Panic]() -> Unit {
    let p = pool[al]();
    let q = pool[al]();
    let a = gen_new(p, Leaf { name: "a" });
    let _i = gen_new(p, Indirect { peer: a });
    let _gw = gen_new(p, WWrap { w: Watcher { peer: a } });
    let wb = with p { new[p.alloc] Watcher { peer: a } };
    let _gwb = gen_new(p, wb);
    let w_in_p = Watcher { peer: a };
    let _ok_other = gen_new(q, w_in_p);
    destroy[pn] q;
    destroy[pn] p
}
fn main[al: Alloc, pn: Panic]() -> Unit {
    let p = pool[al]();
    let a = gen_new(p, Leaf { name: "a" });
    let w = gen_new(p, Watcher { peer: a });
    let b = gen_new(p, Leaf { name: "b" });
    let old_w = gen_set[pn](w, Watcher { peer: b });
    destroy[pn] old_w;
    destroy[pn] p
}
