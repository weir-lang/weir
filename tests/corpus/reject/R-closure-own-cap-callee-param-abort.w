// corpus.md §5.C R-closure-own-cap-callee-param-abort ❌ W-ExplicitDrop: a callee that supplies its own capability parameter for a closure's aborts through it, as its summary says, so the caller takes that A edge through what it supplies
// `run` hands the closure its `q`, which `main` supplies as `cp`: the closure's panic through `p` aborts to `cp`'s `with`, crossing `g` (explicit-drop monitor; decision 1020's boundary).
//~ ERROR W-ExplicitDrop @11
//~ UNCHECKED violation explicit-drop
struct Guard: destruct {} drop { event("drop:guard") }
handler CatchAll for Panic { raise panic(m: Str) { event("outer"); 0 } }
fn run<T: linear>[q: Panic](f: fn[p: Panic]() -> T) -> T { f[q]() }
fn main() -> Int {
    with cp = CatchAll {
        let g = Guard {};
        let v = run<Int>[cp](fn[p: Panic] || -> Int { p.panic("boom") });
        destroy g;
        v
    }
}
