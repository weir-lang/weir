// corpus.md §5.L.4 A-store-shared-beside-mut-field ✅ R-Store clause 16: `put` keeps nothing of its `&Int` in a struct holding one `&mut Int`, so the `Int` is written, then lent beside that struct again
//~ OUTCOME value 5
struct Left: forget { s: &mut Int }
fn put(left: &mut Left, b: &Int) -> Unit { *left.s = *b }
fn main() -> Int {
    let a = 1; let b = 2;
    let l = Left { s: &mut a };
    put(&mut l, &b);
    b = 5;
    put(&mut l, &b);
    a
}
