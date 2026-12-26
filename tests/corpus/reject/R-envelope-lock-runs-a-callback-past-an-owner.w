// corpus.md §5.K.207 R-envelope-lock-runs-a-callback-past-an-owner ❌ R-Envelope: a function hands its callback to a lock while it holds a box; its caller's closure throws
// The same of a callback parameter, whose envelope then has no abort.
//~ ERROR R-Envelope @7
//~ UNCHECKED violation explicit-drop
struct N: forget copy { v: Int }
fn f2[al: Alloc, lk: Lock](b: Box[_] N, g: fn(&mut Int) -> Int) -> Int { let m = mutex(1); let r = lk.with_lock(&m, g); destroy b; 1 }
fn main[al: Alloc, t: Throw, lk: Lock]() -> Int { f2[al, lk](new[al] N { v: 1 }, |q: &mut Int| -> Int { if true { t.throw("m"); () } else { () }; 1 }) }
