// corpus.md §5.K.208 R-init-by-an-out-parameter-in-one-branch ❌ R-Init: `init(&mut s)` in one branch alone makes `s` whole there, so the join has it half made; `init` never writes its `out` parameter, a fault of its own
// Found by breaking the self-hosted check: with a mutant of `joins_unset` (flow.weir) it told otherwise, and no other case showed it.
//~ ERROR R-Init @7
//~ ERROR R-Init @11
//~ UNCHECKED ill-formed
struct S: forget copy { a: Int, b: Int }
fn init(p: &out S) -> Unit {}
fn main() -> Int {
    let s: S = uninit;
    if true { init(&mut s); } else {};
    s.a +% s.b
}
