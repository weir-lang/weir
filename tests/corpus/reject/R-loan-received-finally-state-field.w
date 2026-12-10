// corpus.md §5.S.2 R-loan-received-finally-state-field ❌ R-Loan: `finally` borrows `*self.r` of its handler's `mut r: &mut &mut Int` shared, writes `**self.r`, then reads through the borrow: static only (decision 7136)
// R-Loan clauses 14-15: the write goes through the `&mut` that the storage `v` borrows holds, so it ends `v`'s loan. No UNCHECKED line: frozen-referent treats a borrow of handler state as `FREE` (core.md §8.23 [GAP]), so the unchecked run ends `value 5` and no monitor can see it. Witness: spikes/r7100-entry/l-finally-mm.w (cell G9, spikes/r7100-entry/entry-audit.md).
//~ ERROR R-Loan @10
effect Poke { tail op poke() -> Int; }
handler HP(mut r: &mut &mut Int) for Poke {
    tail poke() { 0 }
    finally {
        let v = &*self.r;
        **self.r = 5;
        let z = **v;
    }
}
fn main() -> Int {
    let n = 0;
    let m = &mut n;
    let x = with c = HP(&mut m) { 0 };
    n
}
