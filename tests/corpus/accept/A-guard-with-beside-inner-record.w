// corpus.md §5.Q A-guard-with-beside-inner-record ✅ `handler Give for Try { fallible get() { abort(0) } }`, `let q = L {}; let v = with t = Give { let x = { let y = with h1 = Give { let a = h1.get(); discard q; let b = t.get(); pr.abort() }; discard q; y } on_abort { let z = with h2 = Give { 0 }; () }; x }; v`

// `t.get()` aborts to `t` from inside `h1`, after `h1.get()` recorded a path to `h1` that owns `q`; the guard runs there, on a flow that no longer owns `q`.
// The guard's `with h2` sits at `h1`'s level. Weir's `check_with` sets the paths recorded before it aside, so `h2` joins only its own body's and weir accepts.
// The kernel model's `runGuard` left `h1`'s path in place, so `h2`'s exit joined it and reported R-Linear on `q`, until decision 803 set the guarded expression's
// paths aside while the guard runs, as weir does. The program ends with `h1.get()`'s abort: `y`, `x` and `v` are 0.
//~ OUTCOME value 0
struct L: linear {}
effect Try { fallible op get() -> Int; }
handler Give for Try { fallible get() { abort(0) } }
fn main[pr: Process]() -> Int {
    let q = L {};
    let v = with t = Give {
        let x = { let y = with h1 = Give { let a = h1.get(); discard q; let b = t.get(); pr.abort() }; discard q; y } on_abort { let z = with h2 = Give { 0 }; () };
        x
    };
    v
}
