// corpus.md §5.K.155 R-loan-boxed-mut-param-field-closure ❌ R-Loan: a closure writes through `r`, re-pointed at `(**b).f` of a boxed `&mut` parameter, while `s` borrows `(**b).f.x`: where the store or the write lands is the walk of R-Store clause 9 (decision 16260)
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
struct Tok: forget { x: Int }
struct S2: forget { f: Tok }
fn ap(f: fn() -> Int) -> Int { f() }
fn go[fr: Free](b: Box[_] &mut S2) -> Int {
    let a = Tok { x: 1 }; let r = &mut a;
    let f = || -> Int { let s = &(**b).f.x; (*r).x = 5; *s };
    r = &mut (**b).f;
    let z = ap(f); destroy[fr] b; z
}
fn main[al: Alloc, fr: Free]() -> Int { let i = S2 { f: Tok { x: 2 } }; let b: Box[_] &mut S2 = new[al] (&mut i); go[fr](b) }
