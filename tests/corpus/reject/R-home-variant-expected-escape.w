// corpus.md §5.D.1 R-home-variant-expected-escape ❌ R-Escape: a variant literal homed in arena `s` by its annotation cannot leave `s`'s block, though it holds nothing there: its type names `s` (decision 10780)
//~ ERROR R-Escape @8
enum Val: destruct { Null, Num(Int), Boxed(Box[home] Int) }
fn main[al: Alloc]() -> Int {
    let v = {
        let s = arena[al]();
        let x: Val[s] = Null;
        x
    };
    forget v;
    0
}
//| let v = { let s = arena[al](); let x: Val[s] = Null; x };
