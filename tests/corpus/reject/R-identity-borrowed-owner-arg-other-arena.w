// corpus.md §5.D.1 R-identity-borrowed-owner-arg-other-arena ❌ R-Home: `val<r: region>(o: &Arena[r], b: Box[r] P)` given `&a1` and a box in `a2`: the borrowed owner's brand fixes `r` to `a1`, so the box is in another region
// Decision 12876's finding, closed: an owner parameter's written brand is a region position, paired with the owner passed (R-Home clause 6). Unchecked, `region-identity` follows no borrow, so the run ends in an outcome (value 1); the by-value twin R-identity-owner-arg-other-pool fires it.
//~ ERROR R-Home @11
//~ UNCHECKED outcome
struct P: forget { x: Int }
fn val<r: region>(o: &Arena[r], b: Box[r] P) -> Int { let n = b.x; forget b; n }
fn main[al: Alloc]() -> Int {
    let a1 = arena[al]();
    let a2 = arena[al]();
    let b = with a2 { new[a2.alloc] P { x: 1 } };
    let n = val(&a1, b);
    destroy a1;
    destroy a2;
    n
}
