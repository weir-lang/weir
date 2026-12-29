// corpus.md §5.K.208 A-migrate-with-of-a-spawner-in-the-branch-not-taken ✅ R-Migrate: the branch that installs `WorkStealing` performs a `raise` op that destroys an `Rc` and never parks, so nothing it holds crosses a thread (value 0)
// Found by breaking the self-hosted check: with a mutant of `Judge::leaves` (migrate.weir) it told otherwise, and no case of a bounded pass showed it.
//~ OUTCOME value 0
effect T { raise op t(x: Rc[heap] Int) -> Unit;}
handler Tk[fr: Free[heap]] for T { raise t(x: Rc[heap] Int) { destroy x; 0} }
fn main[al: Alloc, fr: Free]() -> Int { if coin() { 0} else { with t = Tk[fr] { with io = WorkStealing { t.t(rc[al](1));} } } }
