// corpus.md §5.V R-root-throw-generic ❌ W-Root
// The root supplies `Throw` only at `Throw<Str>`, so `main[t: Throw<MyErr>]` is rejected (W-Root).
//~ ERROR W-Root @6
//~ UNCHECKED ill-formed
struct MyErr: forget copy { code: Int }
fn main[t: Throw<MyErr>]() -> Unit { t.throw(MyErr { code: 1 }) }
