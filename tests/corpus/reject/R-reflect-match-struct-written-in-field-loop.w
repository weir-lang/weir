// corpus.md §5.W.17 R-reflect-match-struct-written-in-field-loop ❌ R-Loan: a `comptime match` view of a struct holds its loan across the field loop, so a write after the first field's borrow ends it before the second field's
// A struct holds no variant node (R-ShapeStable), so only the view's loan sees the write: `comptime match &x { [v](p) => … }` takes the shared loan `&x` and `p` holds it (decision 11010), the field loop's back edge carries `x.b = 9` to the next field's `&p.[f]` (W-FieldLoop clause 3), and that borrow is R-Loan. Unchecked, frozen-referent reports the second field's borrow.
//~ ERROR R-Loan @11
//~ UNCHECKED violation frozen-referent
struct S: forget copy { a: Int, b: Int }
fn main() -> Int {
    let x = S { a: 1, b: 7 };
    let n = 0;
    comptime match &x {
        [v](p) => comptime for f in v.fields() {
            let r = &p.[f];
            x.b = 9;
            n = n +% 1
        },
    };
    n
}
