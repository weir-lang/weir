// corpus.md §5.K.17 A-escape-outer-guard-reads-what-the-inner-pointed-elsewhere ✅ R-Edge clause 3: an abort that leaves the function runs two guards: the outer one reads the local through the borrow the inner one stored
//~ OUTCOME value ()
fn f[t: Throw]() -> Unit { let x = 1; let y = 2; let r = &y; { { t.throw("x") } on_abort { r = &x } } on_abort { let v = *r; () }; () }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main() -> Unit { with t = Catch { f[t]() } }
