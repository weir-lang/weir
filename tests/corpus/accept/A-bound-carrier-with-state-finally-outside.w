// corpus.md §5.J A-bound-carrier-with-state-finally-outside ✅ R-BoundSupply: R-bound-carrier-with-state-finally's neighbour: the same `with` is installed outside the `within` block, which its body enters after performing `go` (decision 7153)
// The `finally` destroying the state's `D` runs at the `with`'s end, outside the block, which uses nothing from outside it. Performing `go` inside the block would hand it `k`, whose clause row is closed over `l`'s `{foreign}` (R-BoundSupply clause 3).
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect K { tail op go() -> Unit; }
handler KH[l: Lg](d: D) for K { tail go() { () } finally { let x = self.d; destroy x } }
limit soft = names only {Free, Lg, K} ground {heap, block};
fn main() -> Int {
    with l = LgF {
        let v = with k = KH[l](D { n: 1 }) { k.go(); within soft { 1 } };
        v
    }
}
//| effect Lg {
//|     fn lg(n: Int);
//| }
//|
//| extern "C" fn poke(a: Int) -> Int {
//|     a
//| }
//|
//| handler LgF: shared for Lg {
//|     fn lg(n: Int) {
//|         poke(n);
//|     }
//| }
//|
//| struct D: destruct {
//|     n: Int,
//| } drop with Lg {
//|     Lg.lg(self.n)
//| }
//|
//| effect K {
//|     fn go();
//| }
//|
//| handler KH(d: D) for K with Lg {
//|     fn go() {}
//|     finally {
//|         let x = self.d;
//|         destroy x
//|     }
//| }
//|
//| limit soft = names only {Free, Lg, K} ground {heap, block};
//|
//| fn main() -> Int {
//|     with l = LgF {
//|         let v = with k = KH(D { n: 1 }) {
//|             k.go();
//|             within soft { 1 }
//|         };
//|         v
//|     }
//| }
