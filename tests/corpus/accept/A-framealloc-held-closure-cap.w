// corpus.md §5.K.26 A-framealloc-held-closure-cap ✅ a closure with its own capability parameter performs a held op on it: that inner closure is no frame edge (value 7)

//~ OUTCOME value 7
effect Ex2 { once op run2(g: fn[e: Ex2]() -> Unit) -> Unit; tail op spawn(f: held fn() -> Unit) -> Unit; }
handler Sink for Ex2 { once run2(g: fn[e: Ex2]() -> Unit) cont k { resume k(()) } tail spawn(f: fn() -> Unit) { () } }
fn y(i: Int) -> Unit { if i > 0 { with ex = Sink() { ex.run2(fn[e: Ex2] || -> Unit { e.spawn(|| -> Unit { y(i -% 1) }) }) } } else { () } }
fn main() -> Int { y(2); 7 }
