// corpus.md §5.K.208 R-par-by-a-capability-the-handler-has-not ❌ R-Par: a clause runs `par[t]`, where the handler takes no `Threads` and names none
// Found by breaking the self-hosted check: with a mutant of `is_threads` (par.weir) it told otherwise, and no case of a bounded pass showed it.
//~ ERROR R-Par @7
//~ UNCHECKED outcome
effect Go { tail op go() -> Int;}
handler Par for Go shared cross { tail go() {
    par[t] i in 0..4 {}; 0} }
fn main() -> Int { 0}
