// corpus.md §5.K.26 A-framealloc-held-with-closure ✅ a closure passed to a held parameter is no frame edge even when its cap is bound by a `with` in the unit (value 7)

//~ OUTCOME value 7
effect Ex2 { once op run(u: Int) -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Sink for Ex2 { once run(u: Int) cont k { resume k(()) } tail spawn(f: fn() -> Unit) { () } }
fn x(i: Int) -> Unit { if i > 0 { with ex = Sink() { ex.run(i); ex.spawn(|| -> Unit { x(i -% 1) }) } } else { () } }
fn main() -> Int { x(2); 7 }
