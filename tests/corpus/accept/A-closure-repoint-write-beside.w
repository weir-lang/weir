// corpus.md §5.K.34 A-closure-repoint-write-beside ✅ W-ClosureBorrow clause 8: a write to a field beside the `&mut` a cursor holds ends nothing of what that `&mut` may have been given
// `(*pc).k` is an `Int` of the cursor; no `&mut Cur` points into `b`.
//~ OUTCOME value 5
struct Cur: forget { at: &mut Int, k: Int }
fn ap(f: fn() -> Unit) -> Unit { f() }
fn main() -> Int {
    let a = 1; let b = 2;
    let c = Cur { at: &mut a, k: 0 };
    let pc = &mut c;
    ap(|| -> Unit { let s = &b; (*pc).k = 5; let v = *s; () });
    (*pc).at = &mut b;
    c.k
}
