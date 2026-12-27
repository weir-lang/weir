// corpus.md §5.S.2 A-escape-self-reborrow-copied-apart ✅ value 48: R-escape-self-reborrow-copied's neighbours: a borrow of a field `s.w` does not reach, taken through the same `q`, leaves with `s`, and so does an `&mut` stored over the one it was taken through (decision 16733)
//~ OUTCOME value 48
struct Pt: forget copy { x: Int, y: Int }
struct S: forget { p: &Int, w: &mut Int }
fn id(w: &mut Int) -> &mut Int { w }
fn make(q: &mut Pt, z: &Int) -> S {
    let s = S { p: z, w: &mut q.x };
    let c = &mut q.y;
    s.p = &*c;
    s
}
fn step(w: &mut Int, z: &Int) -> S {
    let s = S { p: z, w: w };
    s.w = id(s.w);
    s
}
fn main() -> Int {
    let o = Pt { x: 1, y: 41 };
    let z = 0;
    let n = { let s = make(&mut o, &z); *s.w = 7; *s.p +% *s.w };
    let k = 3;
    let t = step(&mut k, &z);
    *t.w = n;
    *t.p +% *t.w
}
