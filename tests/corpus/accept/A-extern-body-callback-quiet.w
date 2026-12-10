// corpus.md §5.P.2 A-extern-body-callback-quiet ✅ an extern body holds a linear value across a callback the caller passes with no A edge
// As R-extern-body-callback-envelope, with a closure that records an event instead of throwing: `cb`'s envelope excludes only A (decision 311).
//~ OUTCOME value 1
//~ TRACE x
struct Tok: linear { n: Int }
extern "C-unwind" fn call_cu(cb: fn() -> Unit) -> Int {
    let v = Tok { n: 1 };
    cb();
    discard v;
    1
}
fn main() -> Int { call_cu(|| -> Unit { event("x") }) }
