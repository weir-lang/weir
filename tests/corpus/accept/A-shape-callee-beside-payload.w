// corpus.md §5.V A-shape-callee-beside-payload ✅ R-ShapeStable clause 14: `set(x)` writes the `O` one payload binder borrows, behind a place a call returned, and the binder beside it, an `&mut Int`, stands: no `Int` lies in a shape of an `O`
//~ OUTCOME value 11
enum O: forget { N, S(Bool) }
enum E: forget { Pair(O, Int), Off }
struct W: forget { e: E, k: Int }
fn at(w: &mut W) -> &mut E { &mut w.e }
fn set(o: &mut O) -> Unit { *o = N }
fn main() -> Int {
    let w = W { e: Pair(S(true), 4), k: 0 };
    let e = at(&mut w);
    match &mut *e {
        Pair(x, y) => { set(x); *y = *y +% 7; *y },
        Off => 0,
    }
}
