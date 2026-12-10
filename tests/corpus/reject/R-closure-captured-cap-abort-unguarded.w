// corpus.md §5.C R-closure-captured-cap-abort-unguarded ❌ W-ExplicitDrop: a closure's A edge through a capability it captures is its edge wherever it runs, whatever the callee supplies for its own parameters
// The closure panics through `main`'s `cp`, not the `p` `catch_panic` handles, so the abort crosses `g` (explicit-drop monitor; decision 1020's boundary).
//~ ERROR W-ExplicitDrop @12
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
handler CatchPanic<T: linear> for Panic { raise panic(m: Str) { event(m); Err<T, Str>(m) } }
handler CatchAll for Panic { raise panic(m: Str) { event("outer"); 0 } }
fn catch_panic<T: linear>(f: fn[p: Panic]() -> T) -> Result<T, Str> { with h = CatchPanic<T> { Ok<T, Str>(f[h]()) } }
fn main() -> Int {
    with cp = CatchAll {
        let g = Guard {};
        let r = catch_panic<Int>(fn[p: Panic] || -> Int { cp.panic("boom") });
        destroy g;
        match r { Ok(x) => x, Err(m) => 7 }
    }
}
