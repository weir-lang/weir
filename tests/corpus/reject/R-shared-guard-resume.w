// corpus.md §5.H.4 R-shared-guard-resume ❌ R-Loan, R-SharedState
// `g` borrows the `shared` handler's state across `resume` (decision 128: Core W has no `RefCell`; the borrow is the guard).
//~ ERROR R-Loan @7
//~ ERROR R-SharedState @7
effect Lookup { linear op get(key: Int) -> Int; }
handler Memo[al: Alloc](mut cache: Int) for Lookup shared {
    linear get(key: Int) cont k { let g = &mut self.cache; let r = resume k(*g); *g = 0; r }
}
fn main[al: Alloc]() -> Int { with m = Memo[al](5) { m.get(1) } }
//| handler Memo for Lookup { recv shared;
//|     linear fn get(&self, key: u32, k: Cont<u32, R>) -> R { let g = &mut self.cache; let r = k.resume(g[key]); g.clear(); r }
//| }
