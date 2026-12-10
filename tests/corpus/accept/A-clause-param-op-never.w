// corpus.md §5.L.17 A-clause-param-op-never ✅ An op parameter typed `!` is admitted by a clause parameter of any type: the clause binds a value no perform can pass, and `f.never(p.abort())` halts before performing
//~ OUTCOME halt "abort"
effect Never { tail op never(x: !) -> Int; }
handler Take for Never { tail never(x: Int) { x } }
fn main[p: Process]() -> Int {
    with f = Take { f.never(p.abort()) }
}
