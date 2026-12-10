// corpus.md §5.K.14 R-rc-tracked-glue-reads-region ❌ R-RegionRef
// The glue of `Watcher` reads its `Rc[home]` peer, so it performs `get⟨t⟩` in the tracked region `t` that releases it. Unchecked, the run is silent: no monitor fires, so this reject is static only.
//~ ERROR R-RegionRef @9
struct Leaf: forget { x: Int }
struct Watcher: destruct { peer: Rc[home] Leaf } drop { let v = self.peer.x; if v > 0 { event("pos") } else { event("neg") } }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let l = with t { rc[t.alloc](Leaf { x: 1 }) };
    let w = with t { rc[t.alloc](Watcher { peer: rc_clone(&l) }) };
    destroy[] w;
    destroy[] l;
    destroy t
}
//| struct Leaf: forget { x: Int }
