// corpus.md §5.S.4 A-loan-operand-behind-stored-read-first ✅ the neighbour of R-loan-operand-behind-stored-write: `p` is read before the write through `t.m`, and not after
// The loan ends at the write, and nothing holding it is used later.
//~ OUTCOME value 9
struct Tok: forget { x: Int }
struct Mb: forget { m: &mut Tok }
struct P: forget { f: &Tok }
fn touch(p: &mut P, a: &mut Mb) -> Unit { (*p).f = &*(*a).m; }
fn main() -> Int {
    let z = Tok { x: 7 };
    let u = Tok { x: 4 };
    let t = Mb { m: &mut u };
    let p = P { f: &z };
    touch(&mut p, &mut t);
    let r = (*p.f).x;
    t.m.x = 5;
    r +% u.x
}
