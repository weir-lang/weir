// Review r11011's `c1`: `rec` performs a `linear` op whose clause resumes in tail position before
// it recurses, so the clause runs in place (decision 11020), `rec` takes no step frame and its
// calls sit on the machine stack as a plain recursion's do (core.md §1.3). At this depth both
// backends reach the value; tests/native/stack.rs pins the overflow a deep one ends in.
effect E { linear op yield(x: Int) -> Int; tail op total() -> Int; }
handler Sink(mut t: Int) for E {
    linear yield(x: Int) cont k { self.t = self.t +% x; resume k(x) }
    tail total() { self.t }
}
fn rec[e: E, al: Alloc](n: Int) -> Int { if n == 0 { 0 } else { let a = e.yield(1); rec[e, al](n -% 1) +% a } }
fn main[al: Alloc]() -> Int { with s = Sink(0) { rec[s, al](100) +% s.total() } }
