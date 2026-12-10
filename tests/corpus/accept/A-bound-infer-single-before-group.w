// corpus.md §5.P A-bound-infer-single-before-group ✅ `fn h[b: Io, a: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); a.readable(); let v = *r; destroy r; b.readable(); v }` called with `WorkStealing` for `b`

// only `a.readable()` is a migration point while the `Rc` is live, so the failure blames `a`'s `any` alone and `b` keeps the default bound. Value 1. (The name is from decision 120's step order.) Only `a` suspends while the `Rc` is live: inference narrows `a` to `any` alone and leaves `b` migrating.
//~ OUTCOME value 1
fn h[b: Io, a: Io, al: Alloc, fr: Free](x: Int) -> Int { let r = rc[al](x); a.readable() on_abort { destroy r }; let v = *r; destroy r; b.readable(); v }
fn main[al: Alloc, fr: Free]() -> Int { with ws = WorkStealing { with le = LocalExecutor { h[ws, le, al, fr](1) } } }
