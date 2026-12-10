// corpus.md §5.D.2 R-arc-rc-mismatch ❌ W-Type: an `Arc` is not an `Rc` (decision 775)
// The count mode is part of the type: `Rc` decrements non-atomically, so passing an `Arc` where an `Rc` is expected is W-Type. Unchecked, this one-thread run is silent: static only.
//~ ERROR W-Type @5
fn peek[f: Free](r: Rc[_] Int) -> Int { let v = *r; destroy r; v }
fn main[al: Alloc, fr: Free]() -> Int { peek[fr](arc[al](1)) }
//| fn peek(r: Rc<Int>) -> Int with Alloc { *r }
//| fn main() -> Int with Alloc { peek(arc(1)) }
