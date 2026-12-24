// corpus.md §5.W.8 R-closure-out-arg-capture ❌ R-Init: an `&out` argument in a closure initialises storage the closure captures, as an assignment there does; a `T` that must be destroyed is the same
//~ ERROR R-Init @12
//~ ERROR R-Init @17
struct D: destruct { v: Int } drop { () }

fn put(p: &out Int) -> Unit { *p = 3; }

fn put_d(p: &out D) -> Unit { *p = D { v: 3 }; }

fn plain() -> Int {
    let t: Int = uninit;
    let c = || -> Unit { put(&mut t); };
    1
}
fn owed() -> Int {
    let t: D = uninit;
    let c = || -> Unit { put_d(&mut t); };
    1
}

fn main() -> Int { plain() +% owed() }
