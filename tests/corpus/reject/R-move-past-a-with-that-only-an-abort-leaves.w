// corpus.md §5.K.207 R-move-past-a-with-that-only-an-abort-leaves ❌ W-Move: `q` was consumed in the body of a `with`, before the call that aborts to it
// As R-linear-past-a-with-that-only-an-abort-leaves; R-Linear asks for what is left, W-Move for what is used.
//~ ERROR W-Move @12
//~ UNCHECKED violation object-liveness
handler Catch for Throw { raise throw(m: Str) { 0 } }
struct P: linear { a: Int }
fn end(p: P) -> Unit { discard p }
fn fail[t: Throw]() -> ! { t.throw("x") }
fn main() -> Int {
    let q = P { a: 1 };
    let r = with t = Catch { end(q); fail[t]() };
    end(q);
    r
}
