// corpus.md §5.K.207 R-closure-borrow-store-past-handle ❌ W-ClosureBorrow: a closure handed on stores `&x` in the payload of a mutex in an arena, which every copy of the handle reaches after `x` is gone
// A store past a handle, by an assignment, a built-in or a lock's callback, is one outside the closure (W-ClosureBorrow clause 5, decision 16629).
//~ ERROR W-ClosureBorrow @11
//~ UNCHECKED violation borrow-liveness
fn ap(f: fn() -> Unit) -> Unit { f() }
fn main[al: Alloc, lk: Lock]() -> Int {
    let t = arena[al]();
    let c = alloc_ref(t, mutex<Option<&Int>>(None<&Int>()));
    {
        let x = 5;
        ap(|| -> Unit { lk.with_lock(&*c, |o: &mut Option<&Int>| -> Unit { *o = Some<&Int>(&x); }); () });
    };
    lk.with_lock(&*c, |o: &mut Option<&Int>| -> Int { match *o { Some(r) => *r, None => 0 } })
}
