// corpus.md §5.W.29 R-unused-cap ❌ R-UnusedCap: a function declares `al: Alloc` its body never uses: every caller must supply it and every bound hold it, so it is rejected, with a fix deleting it
// `greet` logs through `lg` and allocates nothing. Deleting `al`, and the argument at the call, changes no run; `main`'s `al` is used, supplied to the call.
//~ ERROR R-UnusedCap @6
effect Log { tail op log(m: Str) -> Unit; }
handler Print for Log { tail log(m: Str) { event(m) } }
fn greet[al: Alloc, lg: Log](n: Int) -> Int { lg.log("hi"); n }
fn main[al: Alloc]() -> Int { with lg = Print { greet[al, lg](3) } }
//| effect Log {
//|     fn log(m: Str);
//| }
//| handler Print for Log {
//|     fn log(m: Str) {
//|         event(m)
//|     }
//| }
//| fn greet(n: Int) -> Int with Alloc, Log {
//|     log("hi");
//|     n
//| }
//| fn main() -> Int with Alloc {
//|     with Print { greet(3) }
//| }
