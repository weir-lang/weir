// corpus.md §5.L.4 A-loan-retaken-in-loop ✅ R-loan-retaken-in-loop's neighbour: a loop's next pass takes the place again where nothing it uses holds the last pass's borrow (`r` written whole, a holder it makes anew), or goes through it, as a cursor does
//~ OUTCOME value 13
struct M: forget { m: &mut Int, k: Int }
struct L: forget { v: Int, next: Option<Box[heap] L> }

fn last(l: &mut L) -> &mut Int {
    let p = &mut *l;
    loop {
        match &mut (*p).next {
            Some(n) => p = &mut **n,
            None => break,
        }
    };
    &mut (*p).v
}

fn main[al: Alloc, fr: Free]() -> Int {
    let a = 1;
    let z = 3;
    let r = &mut a;
    for i in 0..3 { r = &mut z; *r = *r +% 1; };
    for i in 0..2 { let q = M { m: &mut z, k: 0 }; *q.m = *q.m +% 1; };
    let l = L { v: 1, next: Some<Box[heap] L>(new[al] (L { v: 2, next: None<Box[heap] L>() })) };
    let e = last(&mut l);
    *e = 5;
    let got = *e;
    destroy[fr] l;
    z +% got
}
