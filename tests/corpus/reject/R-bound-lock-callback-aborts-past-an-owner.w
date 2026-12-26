// corpus.md §5.K.207 R-bound-lock-callback-aborts-past-an-owner ❌ R-Bound: the callback of a lock may abort past a box that the function holds
// `with_lock` runs its callback there, so its aborts are followed as a call's.
//~ ERROR R-Bound @7
//~ UNCHECKED violation explicit-drop
struct N: forget copy { v: Int }
fn f2[al: Alloc, lk: Lock, t: Throw](b: Box[_] N) -> Int { let m = mutex(1); let r = lk.with_lock(&m, |q: &mut Int| -> Int { if true { t.throw("m"); () } else { () }; 1 }); destroy b; 1 }
fn main[al: Alloc, t: Throw, lk: Lock]() -> Int { f2[al, lk, t](new[al] N { v: 1 }) }
