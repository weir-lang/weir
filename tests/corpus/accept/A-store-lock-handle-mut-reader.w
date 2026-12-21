// corpus.md §5.L.4 A-store-lock-handle-mut-reader ✅ value 7: a callee handed an `&mut` of an `Rc` of an `Rc` whose payload holds an `&mut Int`, beside a borrow of another local, only reads through the handles: no `Mutex` lies in either cell, so nothing it is handed can be stored there
// A callee stores past a handle its argument holds only into a `Mutex` the handle's payload holds in place whose payload can hold a borrow (`write_back_owned`'s `cells`, decision 14883); an `&mut` there is written through, never re-pointed, behind the handle (W-Type clause 15).
//~ OUTCOME value 7
struct S2: forget { r: &mut Int }

fn f(x: &mut Rc[heap] Rc[heap] S2, k: &Int) -> Int {
    *(*(*(*x))).r +% *k
}

fn main[al: Alloc]() -> Int {
    let n = 5;
    let k = 2;
    let v0 = S2 { r: &mut n };
    let v1 = rc[al](v0);
    let v2 = rc[al](v1);
    let v = f(&mut v2, &k);
    destroy v2;
    v
}
