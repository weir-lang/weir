// corpus.md §5.L.1 R-sharedresume-struct-field ❌ R-Loan, R-SharedState

// In a `shared` handler, `let g = W { m: &mut self.cache, o: &z }; resume k(*g.m); *g.m = 0`: the later field `o` must not hide that `g` holds a borrow of `self`. No monitor. A struct holds a borrow of `self` and a borrow of a local; the later field must not hide the earlier one.
//~ ERROR R-SharedState @11
//~ ERROR R-Loan @12
struct W: forget { m: &mut Int, o: &Int }
effect Lookup { linear op get(key: Int) -> Int; }
handler Memo[al: Alloc](mut cache: Int) for Lookup shared {
    linear get(key: Int) cont k {
        let z = 0;
        let g = W { m: &mut self.cache, o: &z };
        let r = resume k(*g.m);
        *g.m = 0;
        r
    }
}
fn main[al: Alloc]() -> Int { with m = Memo[al](5) { m.get(1) } }
//| let g = W { m: &mut self.cache, o: &z };
//| let r = resume k(*g.m);
//| *g.m = 0;
