// corpus.md §5.W.18 R-dyn-realtime ❌ R-Residual

// Every `dyn` call performs `diverge` (R-Dyn clause 8: a box may reach itself through a store with no call-graph cycle), which `realtime` excludes. Static only.
//~ ERROR R-Residual @5
fn run(f: &Box[_] dyn fn(Int) -> Int) -> Int within realtime { f(1) }
fn main[al: Alloc, fr: Free]() -> Int {
    let f = dyn[al] |x: Int| -> Int { x };
    let v = run(&f);
    destroy f;
    v
}
