// corpus.md §5.K.34 R-closure-repoint-param-borrow ❌ R-Loan: as R-closure-repoint, the capture given `&mut *b` of an `&mut` parameter `b`, which a shared borrow of `b` itself freezes
//~ ERROR R-Loan @9
//~ UNCHECKED violation frozen-referent
fn ap(f: fn() -> Int) -> Int { f() }
fn go(b: &mut Int) -> Int {
    let a = 1; let r = &mut a;
    let f = || -> Int { let s = &b;
        *r = 5;
        **s };
    r = &mut *b;
    ap(f)
}
fn main() -> Int { let i = 2; go(&mut i) }
