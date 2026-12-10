// corpus.md §5.K.65 R-init-out-arg-partly-set-glue ❌ W-ExplicitDrop: an `&out` argument whose storage already has a field set that needs destruction is overwritten by the callee without it
// `d.g` is set before `init(&mut d)`, and `init` initialises `*p` whole, `p.g` included: the old `G` is never destroyed (explicit-drop monitor). R-Init clause 5 asked only of wholly initialised storage that it need no destruction; a partly initialised one counts its set fields (decision 741). Found by the mutation fuzzer in decision 740's gate runs (`WEIR_MUT_SEED=20261027` mutant 1240610 of A-init-guard-out-abort-to-with), present at a7dba8d9.
//~ ERROR W-ExplicitDrop @14
//~ UNCHECKED violation explicit-drop
struct G: destruct { v: Int } drop { event("g") }
struct D: destruct { x: Int, g: G }
fn init(p: &out D) -> Unit {
    p.x = 1;
    p.g = G { v: 2 };
}
fn main() -> Int {
    let d: D = uninit;
    d.g = G { v: 2 };
    init(&mut d);
    destroy d;
    0
}
