// corpus.md §5.S.7 A-mut-copy-instance-before-write ✅ value 1: the instance built on the parameter `r` is done with before `*r = 5` writes through `r`: the reborrow its construction took is dead by then (hunt h30, decision 7940)
// The accepted neighbour of R-mut-copy-param-instance-write: the copy's loan ends at the write, after `p`'s last use.
//~ OUTCOME value 1
effect Pk2 { tail op peek(f: fn(&Int) -> Int) -> Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek(f: fn(&Int) -> Int) { f(&*self.h) } }
fn g(r: &mut Int) -> Int {
    let v = with a = HS(r) { a.peek(|p: &Int| -> Int { *p }) };
    *r = 5;
    v
}
fn main() -> Int { let n = 1; g(&mut n) }
