// corpus.md §5.K.207 A-pool-glue-boxes-outside-as-it-ends ✅ R-Region: the glue that destroying a pool runs boxes a value on the heap and gives it to a handler: the box outlives the pool
// What is allocated while the pool's cells end is not the pool's. Value 7.
//~ OUTCOME value 7
struct I: forget { n: Int }
effect Put { tail op put(x: Box[_] I) -> Unit; tail op get() -> Int; }
handler H[fr: Free](mut k: Option<Box[_] I>) for Put {
    tail put(x: Box[_] I) { let o = replace(&mut self.k, Some<Box[_] I>(x)); match o { Some(b) => destroy[fr] b, None => () } }
    tail get() { match &self.k { Some(r) => r.n, None => 0 } }
    finally { let o = self.k; match o { Some(b) => destroy[fr] b, None => () } }
}
effect Mk { tail op mk() -> Box[_] I; }
handler HM[a: Alloc] for Mk region a { tail mk() { new[a] I { n: 7 } } }
struct G: destruct { n: Int } drop[m: Mk, p: Put] { p.put(m.mk()) }
fn main[al: Alloc, fr: Free]() -> Int {
    with p = H[fr](None<Box[_] I>) {
        with m = HM[al] { let q = pool[al](); let h = gen_new(q, G { n: 1 }); destroy q };
        p.get()
    }
}
