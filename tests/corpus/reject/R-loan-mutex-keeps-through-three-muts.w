// corpus.md §5.K.155 R-loan-mutex-keeps-through-three-muts ❌ R-Loan: a callee stores `&***a.f` in a mutex `p` holds; the write through `***t.f` ends that loan: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @12
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int, y: Int }
struct S3: forget copy { f: &mut &mut &mut Tok, n: Int }
struct S5: forget { f: Mutex[&Tok], n: Int }
fn touch[lk: Lock](q: &mut S5, a: S3) -> Unit { lk.with_lock(&(*q).f, |y4: &mut &Tok| -> Unit { (*y4) = &(*(*(*a.f))); }); }
fn ap(f: fn() -> Int) -> Int { f() }
fn main[lk: Lock]() -> Int { let z = Tok { x: 7, y: 7 }; let u = Tok { x: 4, y: 4 }; let i1: &mut Tok = &mut u; let i2: &mut &mut Tok = &mut i1; let t: S3 = S3 { f: &mut i2, n: 0 }; let p: S5 = S5 { f: mutex<&Tok>(&z), n: 0 };
touch[lk](&mut p, t);
(*(*(*t.f))).x = 5; ();
let r9 = ap(|| -> Int { lk.with_lock(&p.f, |y4: &mut &Tok| -> Int { (*(*y4)).x }) });
 r9 }
