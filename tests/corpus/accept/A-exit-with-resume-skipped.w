// corpus.md §5.G A-exit-with-resume-skipped ✅ R-With: clause 16, an exit skips a clause's code after its `resume`, so what that code reads may be gone: `after` runs only where the body ends
//~ OUTCOME value 6
//~ TRACE l, after, l, l
struct S: destruct { n: Str } drop { event(self.n) }
effect Y { once op y() -> Int; }
handler O[al: Alloc](b: &S) for Y { once y() cont k { let r = resume k(1); event("after"); event(self.b.n); r } }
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
