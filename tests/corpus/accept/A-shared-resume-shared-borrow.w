// corpus.md §5.S A-shared-resume-shared-borrow ✅ A `shared` clause keeps a shared borrow `g = &self.cache` across `resume` and the body enters `get` again

// a `shared` receiver's uses borrow its state shared, so only an `&mut` borrow conflicts (R-Loan, Mode; decision 144, was R-SharedResume before it; R-shared-guard-reenter is the `&mut` case). Value 20.
//~ OUTCOME value 20
effect Lookup { linear op get(key: Int) -> Int; }
handler Memo[al: Alloc](cache: Int) for Lookup shared {
    linear get(key: Int) cont k { let g = &self.cache; let r = resume k(*g); r +% *g }
}
fn main[al: Alloc]() -> Int { with m = Memo[al](5) { m.get(1) +% m.get(2) } }
