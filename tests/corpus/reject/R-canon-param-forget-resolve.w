// corpus.md §5.K.168 R-canon-param-forget-resolve ❌ R-Canon: `canon<U: forget> Consume<P<U>> = DropIt<P<U>>` is checked as if nothing destroys a `U`, so resolving `Consume<P<D>>` at a `destruct` `D` must not match it
// Decision 2621. Resolution read a declaration parameter's `canon` bounds only (R-Canon clause 5), so `U: forget` was never held: the clause destroyed a `D` whose glue performs `Fs`, which no installation supplies (ambient monitor). Resolution now holds each parameter's instance to its whole bound, as a call's type argument is.
//~ ERROR R-Canon @17
//~ UNCHECKED violation ambient
effect Fs { tail op close(x: Int) -> Unit; }
handler FsLog for Fs { tail close(x: Int) { event("close") } }
effect Consume<Self_> { tail op consume(x: Self_) -> Unit; }
handler DropIt<T> for Consume<T> { tail consume(x: T) { destroy x } }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct P<U>: destruct { u: U }
canon<U: forget> Consume<P<U>> = DropIt<P<U>>;
fn f<T: canon(Consume)>(t: T) -> Int {
    with h = canon Consume<T> { h.consume(t) };
    0
}
fn main() -> Int {
    with fs = FsLog { f<P<D>>(P<D> { u: D { x: 1 } }) }
}
