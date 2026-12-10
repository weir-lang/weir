// corpus.md §5.T R-match-owner-destroyed-arm ❌ R-Owner
//~ ERROR R-Owner @10
//~ UNCHECKED violation object-liveness
struct N: forget { x: Int }
enum E: forget { A, B }
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let e = A;
    match e { A => destroy a, B => () };
    let r = alloc_ref(a, N { x: 7 });
    r.x
}
