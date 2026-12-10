// corpus.md §5.D.1 R-region-param-result-only-escape ❌ R-Escape: a result-only region parameter fixed to arena `s` by its annotation names `s`, so the value cannot leave `s`'s block, though it holds nothing there (decision 10800)
//~ ERROR R-Escape @9
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
fn nul<r: region>() -> Val[r] { Null }
fn main[al: Alloc]() -> Int {
    let v = {
        let s = arena[al]();
        let x: Val[s] = nul();
        x
    };
    forget v;
    0
}
//| let v = { let s = arena(); let x: Val in s = nul(); x };
