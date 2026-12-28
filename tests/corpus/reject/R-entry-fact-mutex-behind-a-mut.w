// corpus.md §5.W.3 R-entry-fact-mutex-behind-a-mut ❌ R-EntryFact: the callee is handed `&mut s` and writes `*b` by the `&mut` that the mutex in `s` holds, under its lock
//~ ERROR R-EntryFact @9
//~ UNCHECKED violation fact
struct B: forget { p: Int }
struct S: forget { c: Mutex[&mut Int] }
fn need(n: Int) -> Int requires n < 4 { n }
fn write[lk: Lock](s: &mut S) -> Unit { lk.with_lock(&s.c, |y: &mut &mut Int| -> Unit { **y = 5 }) }
fn f[lk: Lock](b: &mut B) -> Int { let s = S { c: mutex<&mut Int>(&mut (*b).p) };
    if (*b).p < 4 { write[lk](&mut s); need((*b).p) } else { 0 } }
fn main[lk: Lock]() -> Int { let b = B { p: 2 }; f[lk](&mut b) }
