// corpus.md §5.O.8 R-migrate-device-token-pub ❌ R-Bound: a `pub fn` holds a `Sys` capability across a suspension that its `Dev migrates` may move, and the bound does not say `portable`
// A device's token is as any other's (R-ShareCap): that the root's may go to any thread, the bound has to say. A-migrate-device-token-portable says it.
//~ ERROR R-Bound @5
effect Dev { once op nap() -> Unit; }
pub fn f[s: Sys, d: Dev migrates]() -> Unit {
    let a = sys_run[s](op_timeout(1));
    d.nap();
    let b = sys_run[s](op_timeout(1));
    ()
}
fn main() -> Int { 0 }
