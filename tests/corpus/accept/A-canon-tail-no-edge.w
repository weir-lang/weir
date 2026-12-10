// corpus.md §5.W.17 A-canon-tail-no-edge ✅ R-Canon, R-Edge: a `tail` trait op's installation takes no A edge

// `Eq`'s op is `tail` and its row empty, so the trait bound's clause cannot abort: `h.eq` takes no A edge and the live `g` needs no guard (R-Canon clause 4). Trace `g`; value true.
// --- shared setup ---
effect Eq<Self_> { tail op eq(__self: &Self_, o: &Self_) -> Bool; }
handler EqInt for Eq<Int> { tail eq(__self: &Int, o: &Int) { *__self == *o } }
canon Eq<Int> = EqInt;
struct G: destruct { n: Int } drop { event("g") }
fn same<T: canon(Eq)>(a: &T, b: &T) -> Bool {
    let g = G { n: 0 };
    let r = with h = canon Eq<T> { h.eq(a, b) };
    destroy g;
    r
}
// --- case ---
//~ OUTCOME value true
//~ TRACE g
fn main() -> Bool {
    let i = 2;
    same<Int>(&i, &i)
}
