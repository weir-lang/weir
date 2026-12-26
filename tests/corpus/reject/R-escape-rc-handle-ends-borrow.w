// corpus.md §5.S.2 R-escape-rc-handle-ends-borrow ❌ R-Escape: a borrow of what an `Rc` holds, taken in place, is over where the handle is destroyed or moved
//~ ERROR R-Escape @6
//~ ERROR R-Escape @7
//~ ERROR R-Escape @8
//~ UNCHECKED violation object-liveness
fn whole[al: Alloc]() -> Int { let q = rc[al](7); let y = &*q; destroy q; *y }
fn nested[al: Alloc]() -> Int { let q = rc[al](rc[al](7)); let y = &**q; destroy q; *y }
fn moved[al: Alloc]() -> Int { let q = rc[al](7); let y = &*q; let p = q; let v = *y; destroy p; v }
fn main[al: Alloc]() -> Int { whole[al]() +% nested[al]() +% moved[al]() }
