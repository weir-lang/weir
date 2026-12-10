// corpus.md §5.J A-bound-carrier-with-borrowed-finally-outside ✅ R-BoundSupply: R-bound-carrier-with-borrowed-finally's neighbour: the same `with` is installed outside the `within` block, which its body enters after performing `go` (decision 7153)
// The `finally` destroying the borrowed `D` runs at the `with`'s end, outside the block, which uses nothing from outside it.
//~ OUTCOME value 1
effect Lg { tail op lg(n: Int) -> Unit; }
extern "C" fn poke(a: Int) -> Int { a }
handler LgF for Lg shared { tail lg(n: Int) { poke(n); () } }
struct D: destruct { n: Int } drop[l: Lg] { l.lg(self.n) }
effect K { tail op go() -> Unit; }
handler KH[l: Lg](mut o: &mut Option<D>) for K { tail go() { () } finally { match replace(self.o, None<D>()) { Some(x) => destroy x, None => () } } }
limit soft = names only {Free, Lg, K} ground {heap, block};
fn main() -> Int {
    with l = LgF {
        let o = Some<D>(D { n: 1 });
        let v = with k = KH[l](&mut o) { k.go(); within soft { 1 } };
        destroy o;
        v
    }
}
