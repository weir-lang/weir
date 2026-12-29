// corpus.md §5.K.207 R-conform-finally-hands-its-own-op-on ❌ R-Conform: `finally[c]` calls a function that performs on `c` while it matches on its state and `cancel`s after: an edge to `c` once its delimiter is gone
// The call is made in one arm of a `match`, the `cancel` in tail position after it.
//~ ERROR R-Conform @13
//~ UNCHECKED violation ambient
enum Opt: forget copy { S(Int), N }
effect E { once op park() -> Unit; tail op clear() -> Unit; }
fn f[c: E]() -> Unit { c.clear(); shield { c.park() } }
handler H(mut e: Opt, mut q: Queue[Unit, once]) for E shared {
    once park() cont k { push(self.q, k) }
    tail clear() { self.e = N }
    finally[c] {
        let k = pop(self.q);
        match &self.e { S(p) => { f[c](); cancel k }, N => cancel k };
        drop_empty(self.q)
    }
}
fn main() -> Int { with h = H(S(1), queue()) { h.park() }; 0 }
