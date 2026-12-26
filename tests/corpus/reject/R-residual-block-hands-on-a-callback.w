// corpus.md §5.K.207 R-residual-block-hands-on-a-callback ❌ R-Residual: a `within` block hands its function's callback parameter to an op whose clause runs it
// What a clause runs of what it is handed runs in the block.
//~ ERROR R-Residual @10
limit soft = names only {Free} ground {heap, block};
effect Op { tail op go(f: fn() -> Unit) -> Unit; }
handler H for Op { tail go(f: fn() -> Unit) { f() } }
limit s2 = names only {Free, Op} ground {heap, block};
fn run(f: fn() -> Unit) -> Unit {
  with o = H {
  within s2 {
    ();
    o.go(f)
  } }
}
fn main() -> Int { run(|| -> Unit { () }); 1 }
