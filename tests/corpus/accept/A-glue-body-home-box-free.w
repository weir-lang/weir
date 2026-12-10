// corpus.md §5.K.168 A-glue-body-home-box-free ✅ R-glue-body-home-box-free's neighbour: the glue declares `f: Free[home]`, which the destroy site gives `fr`, and the body's `destroy b` reclaims through it
// Decision 2821. A glue's body frees in `home` through its own capabilities (R-DropRow clause 9); the site resolves `f` as clause 15 says.
//~ OUTCOME value 0
struct P: forget { x: Int }
struct G: destruct { b: Box[home] P } drop[f: Free[home]] { let b = self.b; destroy b }
fn main[al: Alloc, fr: Free]() -> Int {
    let g: G[heap] = G { b: new[al] P { x: 1 } };
    destroy g;
    0
}
