// corpus.md §5.O.8 R-migrate-device-token-clause ❌ R-Bound: a clause uses its `Sys` capability after `resume`, so its handler's resume envelope admits no migration, and the body moves the task
// The envelope is the handler's, whatever a `with` gives it: that the `Sys` here is the root's own changes nothing.
//~ ERROR R-Bound @11
effect Dev { once op nap() -> Unit; }
effect Ask { once op ask() -> Int; }
handler Yields for Dev strict { once nap() cont k { resume k(()) } }
handler Reads[s: Sys, al: Alloc] for Ask {
    once ask() cont k { let r = resume k(1); let b = sys_run[s](op_timeout(1)); r }
}
fn main[s: Sys, al: Alloc]() -> Int {
    with d = Yields { with a = Reads[s, al] { let n = a.ask(); d.nap(); n } }
}
