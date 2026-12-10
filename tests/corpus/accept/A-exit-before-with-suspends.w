// corpus.md §5.K.25 A-exit-before-with-suspends ✅ an exit before a `with` whose body suspends on a handler with no A in its resume envelope does not leave a resumed body
// `if coin() { return 1 }` is recorded in `Flow::exits` before the `with`; only an exit inside the body counts against `H`'s resume envelope (kills `src/check/handlers.rs:623: replace && with || in Checker::check_with`, both). Value 5 on the default path, 1 on the other.
//~ OUTCOME value 5
//~ TRACE eaten
struct T: linear { v: Int }
fn eat(t: T) -> Unit { event("eaten"); discard t }
effect E { once op park() -> Unit; }
handler H[al: Alloc](n: Int) for E {
    once park() cont k { let t = T { v: 1 }; let r = resume k(()); eat(t); r }
}
fn f[al: Alloc]() -> Int { if coin() { return 1 } else { () }; with h = H[al](0) { h.park(); 5 } }
fn main[al: Alloc]() -> Int { f[al]() }
