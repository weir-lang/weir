// corpus.md §5.G R-exit-with-resume-guard ❌ R-Escape: a `return` out of a `with` whose clause guards its `resume`: the guard runs as the exit unwinds the clause, and reads `l`
//~ ERROR R-Escape @11
//~ UNCHECKED violation object-liveness
struct S: destruct { n: Str } drop { event(self.n) }
effect Y { once op y() -> Int; }
handler O[al: Alloc](b: &S) for Y { once y() cont k { resume k(1) on_abort { event(self.b.n) } } }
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
