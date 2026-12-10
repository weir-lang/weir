// corpus.md §5.W.13 R-with-lock-callback-param-borrow ❌ W-ClosureBorrow: a `with_lock` callback parameter whose return type carries a borrow
// kills src/check/calls.rs:2806:38 `||`→`&&` (the `closure.is_none()` disjunct), which would stop a callback parameter (no closure summary) from being rejected for returning a borrow out of the lock.
//~ ERROR W-ClosureBorrow @5
fn peek[l: Lock](m: &Mutex[Int], g: fn(&mut Int) -> &Int) -> Int {
    let r = l.with_lock(m, g);
    *r
}
fn main() -> Int { 0 }
