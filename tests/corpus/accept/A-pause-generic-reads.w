// corpus.md §5.J A-pause-generic-reads ✅ a generic function that performs a `tail` op pauses at no instance
//~ OUTCOME value 2
effect Y { tail op read() -> Int; once op wait() -> Unit; linear op rest() -> Unit; }
handler H for Y {
    tail read() { 1 }
    once wait() cont k { resume k(()) }
    linear rest() cont k { resume k(()) }
}
fn g<T: copy>[y: Y](a: T, b: T) -> T { if y.read() < 1 { a } else { b } }
fn f[y: Y]() -> Int within edges {A} { g<Int>[y](1, 2) }
fn main() -> Int { with y = H { f[y]() } }
