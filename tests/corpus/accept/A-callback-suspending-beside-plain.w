// corpus.md §5.K.112 A-callback-suspending-beside-plain ✅ W-FnValue: a function taking a callback is called with a literal that suspends and one that does not, of one signature
// The first literal may suspend and the second does not. Natively a literal that may step is stepped by an instance of `twice` specialised to it, and the plain instance calls its parameter indirectly, which only a literal that does not step reaches (decision 880: natively, a literal reaches an indirect call only through a binding that holds it without its literal; the signature test refused this program before); `G`'s clause resumes in tail position, so it runs in place (decision 11020), neither literal steps and both reach the plain instance. Trace `a, y, a, y, b, b`.
//~ OUTCOME value 0
//~ TRACE a, y, a, y, b, b
effect Y { linear op y() -> Unit; }
handler G for Y { linear y() cont k { event("y"); resume k(()) } }
fn twice(f: fn() -> Unit) -> Unit { f(); f() }
fn main() -> Int {
    with g = G {
        twice(|| -> Unit { event("a"); g.y() });
        twice(|| -> Unit { event("b") })
    };
    0
}
