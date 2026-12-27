// corpus.md §5.K.207 R-store-op-puts-behind-local-of-param ❌ R-Escape, R-Loan: `gc` copies the `&T` it is lent to a local and hands the op `&mut` of that; the clause, to which `T` is a mutex, stores there what outlives the `with`
// What the op puts through the local's `&mut` may land in what the parameter leads to, which only the caller sees is a mutex (R-Store clause 9, decision 16620).
//~ ERROR R-Escape @13
//~ ERROR R-Loan @15
//~ UNCHECKED violation frozen-referent
effect PutS<T> { tail op puts(x: &mut &T) -> Unit; }
handler OwnS[l: Lock](b: &Int) for PutS<Mutex[Option<&Int>]> { tail puts(x: &mut &Mutex[Option<&Int>]) { let k = self.b; l.with_lock(*x, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(k); }); () } }
fn gc<T>[p: PutS<T>](w: &mut &T) -> Unit { let h: &T = *w; p.puts(&mut h) }
fn main[l: Lock]() -> Int {
    let m = mutex<Option<&Int>>(None<&Int>());
    let n = 5;
    let h = &m;
    with c = OwnS[l](&n) { gc<Mutex[Option<&Int>]>[c](&mut h) };
    n = 7;
    let r = l.with_lock(&m, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } });
    r
}
