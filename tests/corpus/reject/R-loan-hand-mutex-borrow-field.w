// corpus.md §5.K.152 R-loan-hand-mutex-borrow-field ❌ R-Loan: `&mut hh` handed beside `&m`, where `hh`'s field `&Mutex[&Int]` borrows `m`: a callback stores into its payload through the field
// A shared borrow of interior-mutable storage that can keep a borrow is written through (`has_mut_borrow`, `Index::may_write_into`): `g` stores `x` in `m`'s payload through `h` and reads it through `m`, which it takes for distinct storage. Static only (value 2, the `with_lock`s are sequential). (kills `src/check/index.rs` `replace || with && in Index::borrows_into`, under which only an `&mut` part is written through, so `&mut hh` writes nothing `&m` reaches)
//~ ERROR R-Loan @14
struct H: forget { mm: &Mutex[&Int] }
fn g[l: Lock](h: &mut H, m: &Mutex[&Int], x: &Int) -> Int {
    l.with_lock((*h).mm, |c: &mut &Int| -> Unit { *c = x });
    l.with_lock(m, |c: &mut &Int| -> Int { **c })
}
fn main[l: Lock]() -> Int {
    let a = 1;
    let b = 2;
    let m = mutex(&a);
    let hh = H { mm: &m };
    let v = g[l](&mut hh, &m, &b);
    destroy m;
    v
}
