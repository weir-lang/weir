// corpus.md §5.V A-shape-callee-other-type ✅ R-ShapeStable clause 14: a callee handed an `&mut` of storage holding no borrow changes the shapes inside it alone: a borrow of the payload beside it, of a type that lies in no shape of it, stands, where a call's result says no path of either
// `replace(x, …)` and `set(x, …)` write `O`s; `y: &mut Int` can borrow into no `O` (decision 16444).
//~ OUTCOME value 12
enum O: forget { N, S(Bool) }
enum E: forget { Pair(O, Int), Off }
struct W: forget { e: E, k: Int }
fn at(w: &mut W) -> &mut E { &mut w.e }
fn set(o: &mut O) -> Unit { *o = N }
fn main() -> Int {
    let w = W { e: Pair(S(true), 4), k: 0 };
    let e = at(&mut w);
    match &mut *e {
        Pair(x, y) => {
            replace(&mut *x, N);
            *y = *y +% 1;
            set(x);
            *y = *y +% 7;
            *y
        },
        Off => 0
    }
}
