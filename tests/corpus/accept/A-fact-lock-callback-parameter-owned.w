// corpus.md §5.W.1 A-fact-lock-callback-parameter-owned ✅ value 2: R-fact-lock-callback-parameter's neighbour keeps the fact: a payload holding no `&mut` gives the callback nothing outside the mutex to write (decision 16740)
//~ OUTCOME value 2
struct B: forget { p: Int, q: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn a[lk: Lock](b: &mut B, g: fn(&mut Int) -> Unit) -> Int {
    let c = mutex<Int>(1);
    if (*b).p < 4 { lk.with_lock(&c, g); need((*b).p) } else { 0 }
}
fn main[lk: Lock]() -> Int { let b = B { p: 2, q: 3 }; a[lk](&mut b, |y: &mut Int| -> Unit { *y = 5 }) }
