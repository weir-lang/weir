// corpus.md §5.K.208 R-closure-handed-on-answers-its-arguments-payload ❌ W-ClosureBorrow: A-closure-answers-its-arguments-payload's closure, handed to a callback: one report, the one that says it cannot be handed on (backlog L70 item 244)
// R-ShapeStable stood beside it, at the closure's result.
//~ ERROR W-ClosureBorrow @8
enum O: forget copy { N, S(Int) }
fn ap(f: fn(&O) -> &Int, o: &O) -> Int { let a = f(o); *a }
fn main() -> Int {
    let z = 7;
    ap(|p: &O| -> &Int { match &*p { S(x) => x, N => &z } }, &S(3))
}
