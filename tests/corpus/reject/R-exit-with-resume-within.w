// corpus.md §5.G R-exit-with-resume-within ❌ R-Escape: a `return` out of a `with` whose clause resumes inside a `with` of its own, whose `finally` reads `l` as the exit crosses it
//~ ERROR R-Escape @13
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Y { once op y() -> Int; }
effect Nop { tail op nop() -> Int; }
handler Z(b: &S) for Nop { tail nop() { 1 } finally { event(self.b.n) } }
handler O[al: Alloc](b: &S) for Y { once y() cont k { with z = Z(self.b) { resume k(1) } } }
fn f[al: Alloc](c: Bool) -> Int {
    let l = S { n: "l" };
    let r = with o = O[al](&l) {
        let v = o.y();
        if c { destroy l; return 5 } else { v }
    };
    destroy l;
    r
}
fn main[al: Alloc]() -> Int { f[al](true) +% f[al](false) }
