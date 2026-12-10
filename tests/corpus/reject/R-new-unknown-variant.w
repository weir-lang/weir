// corpus.md §5.K.32 R-new-unknown-variant ❌ W-Name

// (kills `src/check/expr.rs:322:44: replace match guard self.idx.variant(name).is_none() with false in Checker<'p>::check_expr_kind`) `new[c] V(…)` names a variant: an unknown one is W-Name, not a payload to check (decision 451).
//~ ERROR W-Name @7
//~ UNCHECKED ill-formed
fn main[alloc: Alloc]() -> Int {
    let b = new[alloc] Missing(1);
    destroy b;
    0
}
