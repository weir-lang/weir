// corpus.md §5.J A-bound-within-inside-handler ✅ a `within names only {} edges {}` block performs a suspending op on a handler it installs
// The handler is made inside the block's extent, so its op is handled there and charges nothing to the limit (R-Residual clause 1), and its suspension captures only frames above its `with`, inside the block: no edge leaves the extent. The monitor's `within` frame excludes it as it does an instance made inside a limited call (`Inst::within`, core.md §8.22).
//~ OUTCOME value 2
effect Y { linear op y() -> Int; }
handler H for Y { linear y() cont k { resume k(2) } }
fn main() -> Int { within names only {} edges {} { with h = H { h.y() } } }
