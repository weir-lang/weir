// corpus.md §5.K.208 A-spawn-callee-leaves-a-task-beside-an-owner ✅ `ask` writes `s` and leaves a task on the caller's executor that reads `p` alone; `serve` goes on writing `s`, which no task was given (value 0)
// Found by breaking the self-hosted check: without what `is_cross` (beside.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ OUTCOME value 0
effect Tasks { tail op spawn(f: held fn() -> Unit) -> Unit; once op yield_now() -> Unit; }
struct P: forget { n: Atomic[Int] }
struct S: destruct { k: Box[home] Int }
fn ask[t: Tasks portable migrates cross inside(p), al: Alloc portable](s: &mut S, p: &P) -> Unit { *s.k = 1; let b = new[al] (2); t.spawn(move(b on_abort { destroy[al] b; }) || -> Unit { let x = fetch_add(&p.n, *b, SeqCst); destroy[al] b; }) }
fn serve[t: Tasks portable migrates cross inside(p, al), al: Alloc portable](p: &P) -> Int { let s = S { k: new[al] (0) }; ask[t, al](&mut s, p); *s.k = 3; let r = *s.k; destroy[al] s; r }
fn main() -> Int { 0 }
