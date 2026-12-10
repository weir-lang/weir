// corpus.md §5.K.14 R-conform-glue-alloc-names-own-struct-kernel ❌ R-Conform: `S`'s glue allocates and names `S` through its capability's effect, so destroying an `S` in a `terminal` clause may diverge
// The divergence call graph (`call_graph`) charges a unit that destroys by type with the glue of every struct its item names: an allocation counts, since its abort destroys its operand. `S`'s glue allocates (`new[a] R {}`) and names `E`, whose op `stop` names `S`, so `drop:S` reaches itself and may perform `diverge` (R-NoAmbient); the `destroy` in `H`'s `terminal` clause `stop` runs it, so the clause may diverge before its outer terminal op (R-Conform, the termination restriction). Inside Kernel W: `KW.check`'s `destroyingUnits` counts `new` beside `destroy` (found by the fragment generator, seed 34859). Static only: the glue performs `note` once and returns.
//~ ERROR R-Conform @9
effect E { tail op note(b: Box[_] R) -> Unit; terminal op stop(s: S) -> !; }
struct R: forget {}
struct S: destruct {} drop[e: E, a: Alloc] { e.note(new[a] R {}) }
handler H[df: Fatal, n: E, a: Alloc] for E {
    tail note(b: Box[_] R) { forget b }
    terminal stop(s: S) { destroy[n, a] s; df.fatal("stop") }
}
fn main() -> Int { 0 }
