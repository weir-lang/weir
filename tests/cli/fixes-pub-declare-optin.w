// R-Bound at a `pub fn`'s parameter declared `migrates cross` whose body needs `portable`
// (decision 6192): the declaration keeps the opt-ins the bound wrote (`declare`).
effect Log { tail op log(x: Int) -> Unit; }
pub fn hold[l: Log migrates cross, io: Io migrates]() -> Unit { io.readable(); l.log(1) }
fn main() -> Int { 1 }
