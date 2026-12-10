// corpus.md §5.L.2 R-shared-guard-reenter ❌ R-Loan, R-SharedState

// A `shared` handler keeps the exclusive guard `g` across `resume`; the resumed body enters `get` again (receiver-loan monitor). A `shared` handler keeps the exclusive guard `g` across `resume`; the resumed body enters `get` again and takes the same state.
//~ ERROR R-Loan @9
//~ ERROR R-SharedState @9
//~ UNCHECKED violation receiver-loan
effect Lookup { linear op get(key: Int) -> Int; }
handler Memo[al: Alloc](mut cache: Int) for Lookup shared {
    linear get(key: Int) cont k { let g = &mut self.cache; let r = resume k(*g); *g = 0; r }
}
fn main[al: Alloc]() -> Int { with m = Memo[al](5) { m.get(1) +% m.get(2) } }
//| linear get(key: Int) cont k { let g = &mut self.cache; let r = resume k(*g); *g = 0; r }
//| with m = Memo(5) { m.get(1) + m.get(2) }
