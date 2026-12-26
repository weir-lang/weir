// corpus.md §5.K.208 A-migrate-a-callback-that-performs-twice ✅ the callback performs its capability twice, and nothing in the program may move a task to another thread
// Found by breaking the self-hosted check: with a mutant of `Judge::owns` (migrate.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 1
effect Log { tail op log(x: Int) -> Unit; }
handler Quiet for Log { tail log(x: Int) { () } }
fn run(f: fn[c: Log]() -> Int within names only {Log} ground {diverge}) -> Int {
    with q = Quiet { f[q]() }
}
fn main() -> Int {
    run(fn[c: Log] || -> Int {
        c.log(1);
        c.log(1);
        1
    })
}
