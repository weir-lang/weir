// corpus.md §5.S.2 A-store-borrow-homed-local ✅ a borrow of an outer local stored into a field of a homed holder `S[heap]` lands in the local's storage (R-Store clause 1), not outside it (value 1)
//~ OUTCOME value 1
struct P: forget { x: Int }
struct S: forget { a: Int, b: &Int, h: Box[home] P }
fn main[al: Alloc, fr: Free]() -> Int {
    let z = 0;
    let y = 2;
    let s: S[heap] = S { a: 1, b: &z, h: new[al] P { x: 1 } };
    s.b = &y;
    destroy s;
    1
}
