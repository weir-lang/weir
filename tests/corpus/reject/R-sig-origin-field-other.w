// corpus.md §5.D.1 R-sig-origin-field-other ❌ R-Loan: `get(&h)`, declared `-> &{h.r} Int`, hands back `&h.a`: the path's root alone is held to in the body, so the result borrows all of `h` its type can point at, and `h.a = 9` ends it (decision 16734)
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct H: forget { r: &Int, a: Int }
fn get(h: &H) -> &{h.r} Int { &h.a }
fn main() -> Int {
    let k = 1;
    let h = H { r: &k, a: 2 };
    let q = get(&h);
    h.a = 9;
    *q
}
