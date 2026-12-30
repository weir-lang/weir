// corpus.md §5.K.208 A-envelope-cleanup-suspends-on-a-portable-cap ✅ a callback's abort runs cleanup that suspends on `e`, and the code after it uses `e` again; `e` is `portable`, so its token may come back on another thread (value 0)
// Found by breaking the self-hosted check: without what `goes` (envelope.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 0
effect Ex { linear op go() -> Unit; }
handler H for Ex shared cross { linear go() cont k { resume k(()) } }
fn run[e: Ex portable migrates cross](f: fn() -> Int within edges {A}) -> Int {
    let v = f() on_abort { e.go(); };
    e.go();
    v
}
handler Ct for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int { with e = H { with t = Ct { run[e](|| -> Int { t.throw("no") }) } } }
