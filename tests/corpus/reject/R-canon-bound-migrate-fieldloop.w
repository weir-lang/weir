// corpus.md §5.W.17 R-canon-bound-migrate-fieldloop ❌ R-Canon

// The mutation fuzzer's shape (A-fieldloop-prefix-last-iteration, `stmt-if > splice-stmt`): `fill`'s reflected literal installs `canon Decode<f>[t]` once per field of `Triple`, checked once over the abstract field against the trait bound. `DecRes` waits on `WorkStealing` decoding `a` and `b`, then throws through the exclusive `Catch` decoding `c`, on the thread the first wait moved the task to. R-Canon clause 3 (decision 619). Unchecked, migration.
// --- shared setup ---
effect Decode<Self_> { fallible op decode(n: usize) -> Self_ row {Throw}; }
struct Res: destruct { tag: Str } drop { event(self.tag) }
fn wait() -> Unit { with io = WorkStealing { io.readable() } }
handler DecRes[t: Throw] for Decode<Res> {
    fallible decode(n: usize) {
        if n == 0usize { t.throw("zero") } else { wait() };
        Res { tag: "one" }
    }
}
// --- case ---
//~ ERROR R-Canon @16
canon Decode<Res> = DecRes;
struct Triple: destruct { a: Res, b: Res, c: Res }
fn fill<T: reflect struct(Decode)>[t: Throw](n: usize) -> T {
    T { [f]: with h = canon Decode<f>[t] { h.decode(n -% f.index) } }
}
handler Catch(tag: Int) for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    with t = Catch(0) {
        let p = fill<Triple>[t](2usize);
        destroy p;
        1
    }
}
