// corpus.md §5.R.6 R-root-loopback-handler ❌ W-Root: `Loopback` is the root's alone, the authority over the simulated network, so no handler may be declared for it

//~ ERROR W-Root @5
effect Dev { tail op nap(n: Int) -> Int; }
handler X for Loopback {}
fn main() -> Int { 1 }
