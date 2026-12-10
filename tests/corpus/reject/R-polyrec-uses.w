// corpus.md §5.V R-polyrec-uses ❌ W-Hole, W-Type
//~ ERROR W-Type @13
//~ ERROR W-Type @15
//~ ERROR W-Type @17
//~ ERROR W-Type @19
//~ ERROR W-Type @21
//~ ERROR W-Type @23
//~ ERROR W-Type @25
//~ ERROR W-Hole @27
//~ ERROR W-Type @27
// Each item reaches itself at a larger type argument through one kind of use: a capability type inside a `fn` type (`E1`), a drop glue's capability type (`D2`), a struct literal (`g3`), a `with` (`h4`), a closure parameter (`c5`), `let` annotations in an `if` branch (`i6`) and a `loop` body (`b7`), and a typed hole (`o8`, also W-Hole) (W-Type clause 13).
effect Ping { tail op ping() -> Unit; }
effect E1<T> { tail op m(cb: fn[e: E1<Option<T>>]() -> Int) -> Int; }
effect E2<T> { tail op m(x: D2<T>) -> Unit; }
struct D2<T>: destruct { v: T } drop[c: E2<Option<T>>] { () }
struct W3<T>: destruct { v: T } drop { let k = g3<T>(0); () }
fn g3<T>(n: Int) -> Int { let w = W3<Option<T>> { v: None<T>() }; destroy w; n }
handler H4<T> for Ping { tail ping() { let k = h4<T>(0); () } }
fn h4<T>(n: Int) -> Int { with p = H4<Option<T>> { 0 } }
struct W5<T>: destruct { v: T } drop { let k = c5<T>(0); () }
fn c5<T>(n: Int) -> Int { let f = |w: &W5<Option<T>>| -> Int { 0 }; n }
struct W6<T>: destruct { v: T } drop { let k = i6<T>(0); () }
fn i6<T>(n: Int) -> Int { if n == 0 { 0 } else { let w: W6<Option<T>> = loop { () }; 0 } }
struct W7<T>: destruct { v: T } drop { let k = b7<T>(0); () }
fn b7<T>(n: Int) -> Int { loop { let w: W7<Option<T>> = loop { () }; () } }
struct W8<T>: destruct { v: T } drop { let k = o8<T>(0); () }
fn o8<T>(n: Int) -> Int { let w = ?h: W8<Option<T>>; destroy w; n }
fn main() -> Int { 0 }
