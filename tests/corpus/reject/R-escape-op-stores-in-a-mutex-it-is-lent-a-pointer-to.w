// corpus.md §5.K.208 R-escape-op-stores-in-a-mutex-it-is-lent-a-pointer-to ❌ R-Escape: `puts` is handed `&mut h` where `h` is `&m`, and its clause stores the handler's field `&n` in the mutex `m`, which outlives `n`
// Found by breaking the self-hosted check: without what `values` (gain.weir) says it told otherwise, and no case or generated program of the suites showed it.
//~ ERROR R-Escape @12
//~ UNCHECKED violation borrow-liveness
effect PutS<T> { tail op puts(x: &mut &T) -> Unit; }
handler OwnS[l: Lock](b: &Int) for PutS<Mutex[Option<&Int>]> { tail puts(x: &mut &Mutex[Option<&Int>]) { let k = self.b; l.with_lock(*x, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(k); }); () } }
fn main[l: Lock]() -> Int {
    let m = mutex<Option<&Int>>(None<&Int>());
    {
        let n = 5;
        let h = &m;
        with c = OwnS[l](&n) { let g = &mut h; c.puts(g) }
    };
    l.with_lock(&m, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } })
}
