// corpus.md §5.S R-loan-closure-holds-mut-self ❌ R-Loan, R-SharedState

// Decision 281: `f` captures `g = &mut self.cache` and is live across `resume`, so it borrows the state exclusively, which a `shared` receiver's `resume` conflicts with (receiver-loan monitor).
//~ ERROR R-SharedState @10
//~ ERROR R-Loan @12
//~ UNCHECKED violation receiver-loan
effect Lookup { linear op get(key: Int) -> Int; }
handler Memo[al: Alloc](mut cache: Int) for Lookup shared {
    linear get(key: Int) cont k {
        let g = &mut self.cache;
        let f = || -> Unit { *g = 0; };
        let r = resume k(*g);
        f();
        r
    }
}
fn main[al: Alloc]() -> Int { with m = Memo[al](5) { m.get(1) +% m.get(2) } }
