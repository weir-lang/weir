// corpus.md §5.K.168 R-glue-body-home-box-free ❌ R-DropRow: `G`'s glue moves its `Box[home] P` out of `self` and destroys it, so the reclaim runs in the glue's scope, where no capability frees in `home`
// Decision 2821 (hole). The checker took `free⟨home⟩` in a glue body as the outer destroy site's to check (`cap_freed` skipped `home`), and the site's `fr` serves `heap`; the run's `destroy b` looks in the glue's own scope, its capabilities alone, and finds no `Free`.
//~ ERROR R-DropRow @7
//~ UNCHECKED violation ambient
// Accepted at ab613238 (explored to `violation[ambient]`); native code reclaimed through the site's `Free`.
struct P: forget { x: Int }
struct G: destruct { b: Box[home] P } drop { let b = self.b; destroy b }
fn main[al: Alloc, fr: Free]() -> Int {
    let g: G[heap] = G { b: new[al] P { x: 1 } };
    destroy g;
    0
}
