// corpus.md §5.D.1 A-identity-region-param-one-region ✅ R-identity-region-param-two-regions with both boxes in the arena: `r` is the arena at both parameters, and `region-identity` stays silent
// Decision 12708.
//~ OUTCOME value 1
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
        let q = new[a.alloc] P { x: 2 };
        pick[a.free](p, q)
    };
    destroy a;
    n
}
