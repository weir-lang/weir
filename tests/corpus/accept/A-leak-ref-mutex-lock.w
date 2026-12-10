// corpus.md §5.K.33 A-leak-ref-mutex-lock ✅ R-Forget: a mutex `leak_ref` gives up is still locked through the reference it returns
// (bug: leaking a mutex marked it destroyed and took its contents, so `with_lock` on the leaked reference was ill-formed) `leak_ref` leaks the mutex's contents in place, as an object's fields, and the lock reads and writes them (value 7).
//~ OUTCOME value 7
fn main[l: Lock, al: Alloc]() -> Int {
    let a = arena[al]();
    let r = with a { leak_ref(a, mutex(5)) };
    l.with_lock(&*r, |g: &mut Int| -> Int { *g = *g +% 2; *g })
}
