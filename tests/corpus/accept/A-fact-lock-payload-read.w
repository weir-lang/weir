// corpus.md §5.W.1 A-fact-lock-payload-read ✅ value 7: R-fact-lock-payload-write's neighbours keep the fact: a callback that reads through its payload's `&mut`, and one that writes the payload itself (decision 16740)
//~ OUTCOME value 7
struct B: forget { p: Int, q: Int }
fn need(n: Int) -> Int requires n < 4 { n }
fn d[lk: Lock](b: &mut B) -> Int {
    let c = mutex<&mut Int>(&mut (*b).p);
    if (*b).p < 4 { lk.with_lock(&c, |y: &mut &mut Int| -> Unit { let z = **y; () }); need((*b).p) } else { 0 }
}
fn e[lk: Lock](b: &mut B) -> Int {
    let c = mutex<Int>(1);
    if (*b).p < 4 { lk.with_lock(&c, |y: &mut Int| -> Unit { *y = 5 }); need((*b).p) } else { 0 }
}
fn main[lk: Lock]() -> Int { let b = B { p: 2, q: 3 }; d[lk](&mut b) +% e[lk](&mut b) +% b.q }
