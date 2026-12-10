// corpus.md §5.P.1 R-bound-onabort-helper ❌ R-Bound

// In the private `fn guarded[t: Throw, p: Panic](x: Int) -> Int { let l = L {}; let n = parse[t](x) on_abort { discard l; boom[p]() }; discard l; n }`, the helper `fn boom[p: Panic]() -> Unit { p.panic("cleanup") }` runs inside an `on_abort` block. Under the default bound that is R-OnAbort in `guarded`'s body, so inference narrows `panic` to `terminal`. `main` supplies `CatchPanic`: R-Bound at the capability argument, with a note at `boom[p]()`. Unchecked, the throw runs the guard and the panic escapes it (cleanup-escape monitor, §8.6). A helper called inside the *caller's* `on_abort` stays R-OnAbort at that call (R-onabort-throw): inference reads only a function's own body. `guarded` calls `boom[p]` inside an `on_abort` block: inference narrows `panic` to `terminal`, which `CatchPanic`'s `raise` clause does not satisfy; unchecked, the panic unwinds out of the `on_abort` block.
//~ ERROR R-Bound @16
//~ UNCHECKED violation cleanup-escape
handler CatchPanic for Panic { raise panic(m: Str) { event("caught"); 0 } }
struct L: linear {}
fn parse[t: Throw](x: Int) -> Int { if x < 0 { t.throw("bad input") } else { x } }
fn boom[p: Panic]() -> Unit { p.panic("cleanup") }
fn guarded[t: Throw, p: Panic](x: Int) -> Int {
    let l = L {};
    let n = parse[t](x) on_abort { discard l; boom[p]() };
    discard l;
    n
}
fn main[t: Throw]() -> Int { with cp = CatchPanic { guarded[t, cp](0 -% 1) } }
