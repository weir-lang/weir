// corpus.md §5.K.206 R-glue-callee-get-after-replay ❌ R-RegionRef: `Watcher`'s glue reads its `Rc[home]` peer three calls down, in `p3`, so it performs `get⟨t⟩` in the tracked region `t` that releases it, as in R-rc-tracked-glue-reads-region
// The `get` atom reaches `p1`'s summary rounds after `main`'s check of the glue read `p1` unpublished, and `main` replays its last check in between: a replayed check that read drop glue is queued again when a function's `get` atoms change, or `main` keeps the glue of an atom-free `p1` and is accepted (found by the mutation pass: `replay_last`'s `delete !`). Unchecked, the run is silent: no monitor fires.
//~ ERROR R-RegionRef @12
struct Leaf: forget { x: Int }
fn p3(p: &Rc[_] Leaf) -> Int { p.x }
fn p2(p: &Rc[_] Leaf) -> Int { p3(p) }
fn p1(p: &Rc[_] Leaf) -> Int { p2(p) }
struct Watcher: destruct { peer: Rc[home] Leaf } drop { let v = p1(&self.peer); if v > 0 { event("pos") } else { event("neg") } }
fn main[al: Alloc]() -> Unit {
    let t = tracked_arena[al]();
    let l = with t { rc[t.alloc](Leaf { x: 1 }) };
    let w = with t { rc[t.alloc](Watcher { peer: rc_clone(&l) }) };
    destroy[] w;
    destroy[] l;
    destroy t
}
