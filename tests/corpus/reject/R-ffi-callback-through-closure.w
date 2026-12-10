// corpus.md §5.K.6 R-ffi-callback-through-closure ❌ R-Envelope

// The closure calls `g` inside a foreign frame, so `g`'s envelope excludes S (foreign-unwind monitor). `helper`'s closure calls `g` inside a foreign frame, so `g`'s envelope excludes S.
//~ ERROR R-Envelope @10
//~ UNCHECKED violation foreign-unwind
effect Park { linear op park() -> Unit; }
handler P for Park { linear park() cont k { resume k(()) } }
extern "C-unwind" fn call_it(n: Int, cb: fn(Int, Int) -> Int) -> Int { cb(n, 1) }
fn helper(g: fn() -> Unit) -> Int { call_it(1, |a: Int, b: Int| -> Int { g(); a }) }
fn main() -> Int { with p = P { helper(|| -> Unit { p.park() }) } }
//| fn helper(g: fn() -> Unit) -> Int { call_it(1, |a: Int, b: Int| -> Int { g(); a }) }
