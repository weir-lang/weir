// corpus.md §5.V A-shape-fields-apart ✅ R-ShapeStable clause 11: a borrow of a payload of one field stands while another field of the same storage is written, whole, through a box's own local, or by a callee through its `&mut`: a parameter, a local, a field two levels down
//~ OUTCOME value 33
enum O: forget { N, S(Int) }
struct W: forget { o: O, e: O, n: Int }
struct D: forget { w: W, z: Int }
fn mk() -> W { W { o: S(3), e: S(4), n: 0 } }
fn clear(o: &mut O) -> Unit { *o = N; }
fn two(o: &mut O, x: &Int) -> Int { *o = N; *x }
fn param(w: &mut W) -> Int {
    match &(*w).o { N => 0, S(x) => { (*w).e = S(9); let a = *x; clear(&mut (*w).e); a +% two(&mut (*w).e, x) } }
}
fn local() -> Int {
    let w = mk();
    match &mut w.o { N => 0, S(x) => { w.e = N; w.n = 2; *x = 5; clear(&mut w.e); *x = *x +% w.n; *x } }
}
fn deep(d: &mut D) -> Int {
    match &(*d).w.o { N => 0, S(x) => { (*d).w.e = N; clear(&mut (*d).w.e); *x } }
}
fn loops() -> Int {
    let w = mk(); let t = 0;
    for i in 0..3 { match &w.o { N => (), S(x) => { w.e = S(i); t = t +% *x; } }; };
    t
}
fn main() -> Int { let w = mk(); let d = D { w: mk(), z: 0 }; param(&mut w) +% local() +% deep(&mut d) +% loops() +% 8 }
