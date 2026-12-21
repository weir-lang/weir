// corpus.md §5.O.3 A-swap-locals-and-boxes ✅ `swap` exchanges two `Int` locals, two owned boxes (no glue run), two fields of one struct and an `Int` field of an `Rc` payload with a local, as `replace` writes in place there
// Each operand is a `&mut` place written as `replace`'s is; the two are distinct places (R-Loan), a field of one struct beside another field included. Neighbours: R-owned-cell-rc-box-swap, R-owner-swap-field.
struct N: forget { k: Int }
struct Pair: forget { a: Int, b: Int }
struct C: forget { n: Int }
fn main[al: Alloc, fr: Free]() -> Int {
    let x = 1;
    let y = 20;
    swap(&mut x, &mut y);
    let p = new[al] N { k: 300 };
    let q = new[al] N { k: 4000 };
    swap(&mut p, &mut q);
    let pr = Pair { a: 50000, b: 600000 };
    swap(&mut pr.a, &mut pr.b);
    let c = rc[al](C { n: 7000000 });
    let d = rc_clone(&c);
    let z = 80000000;
    swap(&mut (*d).n, &mut z);
    let r = x *% 1 +% (*p).k +% pr.a +% (*c).n +% z +% y -% (*q).k +% (*q).k;
    destroy[fr] p;
    destroy[fr] q;
    destroy d;
    destroy c;
    r
}
