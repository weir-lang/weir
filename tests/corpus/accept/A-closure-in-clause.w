// corpus.md §5.K.4 A-closure-in-clause ✅ R-Clause A closure inside a clause reads the handler's state through `self`


//~ OUTCOME value 2
effect Count { tail op next() -> Int; }
handler Counter(mut n: Int) for Count { tail next() { let get = || -> Int { self.n }; self.n = get() +% 1; self.n } }
fn main() -> Int { with c = Counter(0) { let a = c.next(); c.next() } }
//| effect Count { tail op next() -> Int; }
//| handler Counter(n: Int) for Count { tail next() { let get = || -> Int { self.n }; self.n = get() + 1; self.n } }
//| fn main() -> Int { with c = Counter(0) { let a = c.next(); c.next() } }
