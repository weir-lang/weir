// corpus.md §5.D.1 R-identity-region-param-two-regions ❌ R-Home: `pick<r: region>` given a box in the arena and one in `heap` for its two `Box[r] P` parameters, with `r` fixed to the arena by its `Free[r]`
// Decision 12708. The checker fixes `r` from `a.free` and refuses the `heap` box (R-Home at the call). Unchecked, the `region-identity` monitor fires at `pick`'s entry: parameter `b`'s box lies in `heap` where `r` names the arena. Without it the run reached the `ambient` monitor at the second `destroy[fr]`, since `fr` serves the arena only.
//~ ERROR R-Home @17
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
fn pick<r: region>[fr: Free[r]](a: Box[r] P, b: Box[r] P) -> Int {
    let n = a.x;
    destroy[fr] a;
    destroy[fr] b;
    n
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a {
        let p = new[a.alloc] P { x: 1 };
        let q = new[al] P { x: 2 };
        pick[a.free](p, q)
    };
    destroy a;
    n
}
