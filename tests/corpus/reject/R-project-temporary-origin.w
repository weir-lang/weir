// corpus.md §5.L.16 R-project-temporary-origin ❌ R-Escape
// `S { r: &x }.r` reads a field out of a temporary: the value borrows what the temporary did, which `place_ty` dropped (it checked the temporary for its type only), so `b` kept a borrow of `x` past its block (decision 302; found by mutation, `expr-replace` on R-borrow-field-origin).
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
struct S: forget {
    r: &Int,
}

fn main() -> Int {
    let b = {
        let x = 1;
        S { r: &x }.r
    };
    *b
}
