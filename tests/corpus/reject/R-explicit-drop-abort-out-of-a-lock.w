// corpus.md §5.K.207 R-explicit-drop-abort-out-of-a-lock ❌ W-ExplicitDrop: the callback of a lock aborts past the call while a box is live, and while one waits for its place in a struct
// Found by selfhost/fuzz (111634408): the self-hosted check followed no abort out of a lock.
//~ ERROR W-ExplicitDrop @10
//~ ERROR W-ExplicitDrop @17
//~ UNCHECKED violation explicit-drop
struct P: forget copy { a: Int }
fn live[al: Alloc, fr: Free, lk: Lock](m: &Mutex[Int]) -> Unit {
    with t = Catch {
        let y = new[al] P { a: 1 };
        let x = lk.with_lock(m, |z: &mut Int| -> Int { t.throw("m"); 1 });
        destroy y
    }
}
fn waits[al: Alloc, fr: Free, lk: Lock](m: &Mutex[Int]) -> Unit {
    with t = Catch {
        let y = new[al] P { a: 1 };
        let x = H { x: y, c: lk.with_lock(m, |z: &mut Int| -> Int { t.throw("m"); 1 }) };
        destroy x
    }
}
struct H: destruct { x: Box[home] P, c: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[al: Alloc, fr: Free, lk: Lock]() -> Unit { let m = mutex(0); live[al, fr, lk](&m); waits[al, fr, lk](&m) }
