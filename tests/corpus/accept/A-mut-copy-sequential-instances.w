// corpus.md §5.S.7 A-mut-copy-sequential-instances ✅ value 5: two instances built one after the other on copies of one `&mut` parameter: the first is done with before the second reborrows (hunt i20, decision 7940)
// The accepted neighbour of R-mut-copy-two-instances-param.
//~ OUTCOME value 5
effect Pk2 { tail op peek(f: fn(&Int) -> Int) -> Int; }
handler HS(mut h: &mut Int) for Pk2 shared { tail peek(f: fn(&Int) -> Int) { f(&*self.h) } }
effect Y { linear op wait() -> Unit; }
handler HY(mut q: &mut Int) for Y { linear wait() cont k { *self.q = 5; resume k(()) } }
fn g(r: &mut Int) -> Int {
    let v = with y = HY(r) { y.wait(); 0 };
    with a = HS(r) { a.peek(|p: &Int| -> Int { *p }) +% v }
}
fn main() -> Int { let n = 1; g(&mut n) }
