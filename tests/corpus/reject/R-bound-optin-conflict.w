// corpus.md §5.P.3 R-bound-optin-conflict ❌ W-Type, W-Type, R-UnusedCap

// `[io: Io any migrates]` and `[t: Tasks local cross]` declare an opt-in beside the attribute it opts out of. A bound that declares an opt-in and the attribute it opts out of is W-Type (decision 140).
//~ ERROR R-UnusedCap @9
//~ ERROR W-Type @8
//~ ERROR W-Type @9
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; }
pub fn f[io: Io any migrates]() -> Unit { io.readable() }
pub fn g[t: Tasks local cross]() -> Unit { () }
fn main() -> Unit { with io = LocalExecutor { f[io]() } }
