// corpus.md §5.R.3 R-root-only-threads ❌ W-Root

// A user handler for `Threads`: only the root starts threads. Static only. Only the root implements `Threads` (W-Root): a user handler would make thread creation an authority anyone can mint.
//~ ERROR W-Root @5
handler MyThreads for Threads { tail start() { () } }
fn main() -> Int { 0 }
