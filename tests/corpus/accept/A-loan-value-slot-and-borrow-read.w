// corpus.md §5.L.4 A-loan-value-slot-and-borrow-read ✅ R-Loan clause 32 × R-Store clause 18: R-loan-value-slot-and-borrow's neighbours: a callee, or a lock's body, that reads both parts, writes past them or stores a borrow of its own; and a counter beside the borrow, which holds no `&mut`
//~ OUTCOME value 34
struct F: forget { a: &mut &Int, b: &Int }
struct S: forget { w: &mut Int, n: Int }
struct C: forget { n: &mut Int, b: &Int }
fn read(f: F) -> Int { **f.a +% *f.b }
fn deep(f: F) -> Int { read(f) }
fn own(f: F) -> Int { *f.a = &7; *f.b }
fn count(c: C) -> Int { *c.n = *c.n +% *c.b; *c.n }
fn main[l: Lock]() -> Int {
    let x = 1; let z = 3; let p = &z;
    let r = read(F { a: &mut p, b: &x }) +% deep(F { a: &mut p, b: &x }) +% own(F { a: &mut p, b: &x });
    let k = { let m = mutex(F { a: &mut p, b: &x }); l.with_lock(&m, |f: &mut F| -> Int { **f.a +% *f.b }) };
    x = 9;
    let o = 4; let s = S { w: &mut o, n: 5 };
    let c = count(C { n: &mut s.n, b: &*s.w });
    *s.w = 1;
    r +% k +% c +% *p +% *s.w
}
