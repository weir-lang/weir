// corpus.md §5.D.1 A-handler-generic-own-cap-finally ✅ W-Type
// `Hold<T>`'s `finally[j]` reads `j.read(): T`: checked in `Hold`'s body instance, whose facts `with h = Hold<Int>(7)` instantiates, the own capability is seen at `Rd<T>`, not the instance's `Rd<Int>` (decision 265; before it, `expected T, found Int` in the recheck at the `with`).
//~ OUTCOME value 7
effect Rd<T: forget copy> { tail op read() -> T; }
handler Hold<T: forget copy>(v: T) for Rd<T> {
    tail read() { self.v }
    finally[j] { let w: T = j.read(); w }
}
fn main() -> Int {
    with h = Hold<Int>(7) { h.read() }
}
