// corpus.md §5.K.149 R-for-reinit-moved-empty-range ❌ W-Move: a counted `for` assigns `s` again after it was moved, but runs no iteration for `n = 0`, so `take(s)` after it reads a moved-out place
// R-for-init-empty-range's ownership: `S` owes nothing, so the head reports nothing where the back edge owns `s` and the entry does not, and the loop ended on its back edge's ownership (decision 8720).
//~ ERROR W-Move @13
//~ UNCHECKED violation object-liveness
struct S: destruct { a: Int }
fn take(s: S) -> Int { s.a }
fn f(n: Int) -> Int {
    let s = S { a: 1 };
    let k = take(s);
    for i in 0..n {
        s = S { a: 2 };
    };
    k +% take(s)
}
fn main() -> Int { f(0) }
//| let s = S { a: 1 };
//| let k = take(s);
//| for _ in 0..n { s = S { a: 2 }; }
//| k + take(s)
