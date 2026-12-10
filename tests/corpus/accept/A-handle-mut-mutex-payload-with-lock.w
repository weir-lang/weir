// corpus.md §5.S.2 A-handle-mut-mutex-payload-with-lock ✅ value 5: a `Mutex` payload holding `&mut n` written through inside `with_lock`'s callback, then reborrowed and read
// An `&mut` in a `Mutex` payload reached inside `with_lock` keeps its uniqueness (decision 82; decision 7713): the callback's `&mut S2` is exclusive.
//~ OUTCOME value 5
struct S2: forget { r: &mut Int }
fn main[l: Lock]() -> Int { let n = 0; let m = mutex(S2 { r: &mut n }); let v = l.with_lock(&m, |p: &mut S2| -> Int { *(*p).r = 5; let s = &*(*p).r; *s }); v }
