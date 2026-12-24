// corpus.md §5.R.8 R-disk-lose-mut-fd ❌ W-Type (R-Device clause 13): `disk_lose` takes `&f` of an `Fd`, and no `&mut Fd`, as every device op that only names a descriptor
//~ ERROR W-Type @4
fn lose[lb: Loopback](f: &Fd) -> Int { disk_lose[lb](f, 0) }
fn lose_mut[lb: Loopback](f: &mut Fd) -> Int { disk_lose[lb](f, 0) }
fn main() -> Int { 0 }
