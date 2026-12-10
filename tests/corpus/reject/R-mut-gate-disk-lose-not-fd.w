// corpus.md §5.K.196 R-mut-gate-disk-lose-not-fd ❌ W-Type: `disk_lose[lb](5, 0)`: the first operand of `disk_lose` is the `&Fd` whose unsynced changes it loses, not an `Int` (R-Device clause 13)
// (kills `src/check/builtins.rs:135:28: delete ! in Checker<'p>::check_builtin`, as of b3dd1345, under which only an operand already in error was reported and the `Int` was accepted)
//~ ERROR W-Type @6
//~ UNCHECKED ill-formed
fn main[lb: Loopback]() -> Int {
    disk_lose[lb](5, 0)
}
