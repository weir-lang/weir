// corpus.md §5.W.7 A-replace-handler-state ✅ `replace` stores into a field of handler state and returns the old value
// `&mut self.n` types as `&mut Int` like any field place; the first `next` returns the 0 it replaces, the second the 5 it stored.
//~ OUTCOME value 5
effect Count { tail op next() -> Int; }
handler Counter(mut n: Int) for Count { tail next() { replace(&mut self.n, 5) } }
fn main() -> Int { with c = Counter(0) { let a = c.next(); c.next() } }
