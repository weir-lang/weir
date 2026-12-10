// corpus.md §5.K.147 A-closure-cap-op-named-retire-no-glue ✅ R-Residual: `c.retire(1)` through a closure's capability parameter `c: Bin`, an effect of the program's with an op named `retire`, retires nothing: `f` runs no drop glue, so `g`, within `quiet` (no `diverge`), may call it though `f` names `Node`, whose glue loops (decision 7801; value 2)

// The divergence call graph resolves a perform's capability to its binder in scope (`walk::binder`; `call_graph`'s `effect_of`): here the closure literal's capability parameter, of effect `Bin`. Only a `retire` on a `Retire` capability, or on a name it cannot resolve, destroys a value, and a unit that destroys runs the glue of every struct its item names (`Node`'s, which has `diverge`). Each mutant the landing pass of decision 7746 left unkilled that resolves `c` to no effect (the closure arm deleted, its name compared with `!=`), drops the `op == "retire"` test, or takes any effect but `Retire` for one, gave `f` that glue, and `g` R-Residual (mutants.land/883364ec-7fe277dc.txt). R-retire-glue-runs-named-structs is a real retirement.
//~ OUTCOME value 2
struct Node: destruct { key: Int } drop { loop { break }; () }
effect Bin { tail op retire(x: Int) -> Unit; }
handler B for Bin { tail retire(x: Int) { () } }
limit quiet = names only {} ground {};
fn f(n: &Node) -> Int {
    let k = fn[c: Bin] || -> Unit { c.retire(1) };
    with b = B { k[b]() };
    n.key
}
fn g(n: &Node) -> Int within quiet { f(n) }
fn main() -> Int { let n = Node { key: 2 }; let v = g(&n); destroy n; v }
