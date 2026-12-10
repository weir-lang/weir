// corpus.md §5.K.4 R-conform-once-for-tail ❌ R-Conform A `once` clause is more permissive than the `tail` op it implements


//~ ERROR R-Conform @6
effect Get { tail op get() -> Int; }
handler Lazy for Get { once get() cont k { resume k(1) } }
fn main() -> Int { with g = Lazy { g.get() } }
//| effect Get { tail op get() -> Int; }
//| handler Lazy for Get { once get() cont k { resume k(1) } }
//| fn main() -> Int { with g = Lazy { g.get() } }
