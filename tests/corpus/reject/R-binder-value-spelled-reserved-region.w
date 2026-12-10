// corpus.md §5.V R-binder-value-spelled-reserved-region ❌ W-Name Plain values bound as `home`, `caller` and `foreign`: values and region binders share a namespace (W-Name clause 5), so the reserved spellings are refused to every value binder (decisions 3790, 5041)
//~ ERROR W-Name @6
//~ ERROR W-Name @7
//~ ERROR W-Name @8
fn main() -> Int {
    let home = 4;
    let caller = home +% 1;
    let foreign = caller +% 1;
    foreign
}
