// corpus.md §5.S.1 A-spawn-callback-quiet-view ✅ R-Spawn: a non-portable callback capturing a view, handed beside the handle a callee writes (value 9)
// `rw<q>(g: fn() -> Int, y: Ref[q] Node)` writes `y` and then runs `g`, which reads through a captured `&*y`; a callback that is not `portable` runs on its receiver's thread only, and a child the receiver starts writes nothing it shares (clause 14), so its captures are not handed (R-Spawn clause 15).
//~ OUTCOME value 9
// --- case ---
struct Node: forget copy { v: Int }
fn rw<q: region>(g: fn() -> Int, y: Ref[q] Node) -> Int {
    y.v = 9;
    g()
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    let y = alloc_ref(a, Node { v: 1 });
    let c = &*y;
    rw(|| -> Int { (*c).v }, y)
}
