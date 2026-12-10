// corpus.md §5.K.201 R-wf-memo-region-out-of-scope ❌ W-Name, W-Type: a type naming a region is walked again where that region has ended, so its region is unbound there
// `Option<Box[a] Int>` is walked clean inside the block that binds owner `a`, and again past it, where `a` is no region in scope (W-Name; `ffrom_bits` takes the walk of its type argument as its only region check, and W-Type at both sites since it makes a float). The well-formedness memo keeps only types over plain types and type parameters (decision 6042, `wf_plain`), so a type naming a region is never answered from it. (kills `src/check/mod.rs:289:5: replace wf_plain -> bool with true`, `1097:23: replace && with || in Checker<'p>::check_ty_wf_in` and `1097:55: replace && with || in Checker<'p>::check_ty_wf_in`: a walk would be kept whatever its type names, so the first walk's type was kept and the second site's W-Name went unreported)
//~ ERROR W-Type @9
//~ ERROR W-Name @12
//~ ERROR W-Type @12
fn main[al: Alloc]() -> Int {
    {
        let a = arena[al]();
        let y = ffrom_bits<Option<Box[a] Int>>(0u64);
        destroy a;
    };
    let z = ffrom_bits<Option<Box[a] Int>>(0u64);
    0
}
