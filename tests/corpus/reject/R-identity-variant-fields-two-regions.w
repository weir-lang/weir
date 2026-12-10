// corpus.md §5.D.1 R-identity-variant-fields-two-regions ❌ R-Home: a variant `V(Box[home] P, Box[home] P)` made of a heap box and an arena box
// Decision 12874 (a mutant of the review's diff survived without it). Unchecked, `region-identity` fires at the literal: its two fields typed `home` lie in two regions.
//~ ERROR R-Home @10
//~ UNCHECKED violation region-identity
struct P: forget { x: Int }
enum E: forget { V(Box[home] P, Box[home] P), N }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let n = with a {
        let e = V(new[al] P { x: 1 }, new[a.alloc] P { x: 2 });
        let n = match &e { V(x, y) => x.x +% y.x, N => 0 };
        forget e;
        n
    };
    destroy a;
    n
}
