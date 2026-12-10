// corpus.md §5.R.8 R-disk-settle-reactor ❌ R-Device, W-Type: `disk_unsynced`, `disk_settle` and `disk_lose` take the root's `Loopback`, whose tree is the simulated disk a crash settles; the process's device (`Reactor`) is the host's disk, which no program crashes; `who` and `how` are `Int`s, and `disk_lose`'s first operand a `&Fd`, its second an `Int`

//~ ERROR R-Device @10
//~ ERROR R-Device @11
//~ ERROR W-Type @12
//~ ERROR W-Type @13
//~ ERROR R-Device @17
//~ ERROR W-Type @18
fn main[rx: Reactor, lb: Loopback]() -> Int {
    let n = disk_unsynced[rx](0 -% 1);
    let m = disk_settle[rx](0 -% 1, 0);
    let o = disk_settle[lb](0 -% 1, true);
    let p = disk_unsynced[lb](true);
    n +% m +% o +% p
}
fn lose[rx: Reactor, lb: Loopback](d: &Fd) -> Int {
    let n = disk_lose[rx](d, 0);
    let m = disk_lose[lb](0, d);
    n +% m
}
