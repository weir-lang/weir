// corpus.md §5.K.208 A-escape-an-executor-installed-in-a-closure-called-twice ✅ each call of the closure installs its own executor, which ends with it
// Found by breaking the self-hosted check: with a mutant of `installs` (nodes.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
fn main() -> Int {
    let mzf1 = || -> Unit { with io = WorkStealing { io.readable(); }; };
    mzf1();
    mzf1();
    0
}
