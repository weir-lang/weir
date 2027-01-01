// corpus.md §5.R.3 R-root-only-threads ❌ W-Root

// A user handler for `Threads`: only the root starts threads. Static only. Only the root implements `Threads` (W-Root): a user handler would make thread creation an authority anyone can mint.
//~ ERROR W-Root @5
handler MyThreads for Threads {
  tail start() { () }
  tail name_errno(name: &Slice u8) { Err<Unit, Int>(22) }
  tail pin_errno(cpus: &Slice u8) { Err<Unit, Int>(22) }
  tail cpus_errno(b: &mut Slice u8) { Err<usize, Int>(22) }
  tail stack_size(bytes: usize) { () }
  tail threads_refused() { 0usize }
  tail cpu_quota() { 0usize }
}
fn main() -> Int { 0 }
