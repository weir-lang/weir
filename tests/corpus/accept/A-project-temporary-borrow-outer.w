// corpus.md §5.L.16 A-project-temporary-borrow-outer ✅ A field read out of a temporary borrows only what the temporary did
// `S { r: &outer }.r` and `mk(&outer).r` keep a borrow of `outer`, which outlives the blocks; `n`, read out of a temporary that borrows the inner `x`, is an `Int` and borrows nothing (decision 302).
//~ OUTCOME value 13
struct S: forget { r: &Int, n: Int }
fn mk(x: &Int) -> S { S { r: x, n: *x } }
fn main() -> Int {
    let outer = 4;
    let a = { let x = 1; S { r: &outer, n: x }.r };
    let b = { let x = 2; mk(&outer).r };
    let c = { let x = 5; mk(&x).n };
    *a +% *b +% c
}
