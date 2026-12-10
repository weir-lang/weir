// corpus.md §5.S.2 A-loan-result-behind-mut-written-through ✅ value 7: a result handed out from behind the `&mut` in an argument's referent is written through and read, with no other borrow of that storage live (decision 5375)
// `get(&mut m)` lends `x` behind `m`'s `&mut`; the write through `p` goes through `m`'s loan, which it keeps, and `x` is read once `p` is done. The neighbour of R-loan-result-behind-mut.
fn get(r: &mut &mut Int) -> &mut Int { &mut **r }
fn main() -> Int {
    let x = 1;
    let m = &mut x;
    let p = get(&mut m);
    *p = 7;
    *m
}
