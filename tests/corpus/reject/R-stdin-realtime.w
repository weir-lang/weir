// corpus.md §5.M.5 R-stdin-realtime ❌ R-BoundSupply: a `realtime` function handed the root's `Stdin`, whose clause row `{io, block}` `realtime` excludes: a read waits for its input (decision 4502)
// `wait_line` declares `realtime`; `main` supplies the root's handler, as R-const-row-realtime's `Stderr`. Static only.
// --- shared setup ---
fn wait_line[i: Stdin]() -> usize within realtime { let b: Array[8] u8 = array_repeat(0u8, 8); match i.read_line(array_view_mut(&mut b)) { Ok(n) => n, Err(e) => 0usize } }
// --- case ---
//~ ERROR R-BoundSupply @8
//~ UNCHECKED violation effect-row
fn main[i: Stdin]() -> usize { wait_line[i]() }
