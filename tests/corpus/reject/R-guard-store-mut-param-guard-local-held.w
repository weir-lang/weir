// corpus.md §5.O.2 R-guard-store-mut-param-guard-local-held ❌ R-Escape, R-Bound: R-guard-store-mut-param-guard-local with the outer local `h` also borrowing `x`
// Decision 3664. The guard's block end reports `h` (R-Escape) but skips `o`'s referent, which the abort path leaving `helper` judges (`stored_through`): a pair a block end reported spares the exit check only when its holder is the parameter or one of its referents, never another local. Borrow-liveness monitor.
//~ ERROR R-Escape @12
//~ ERROR R-Bound @21
//~ UNCHECKED violation borrow-liveness
fn risky[t: Throw](x: Int) -> Int { if x > 0 { t.throw("bad") } else { x } }
fn helper[t: Throw](o: &mut &Int) -> Int {
    let y = 1;
    let h = &y;
    risky[t](1) on_abort {
        let x = 5;
        h = &x;
        let m = o;
        *m = &x
    }
}
handler Catch for Throw { raise throw(m: Str) { 0 } }
fn main() -> Int {
    let y = 0;
    let o = &y;
    let v = with t = Catch { helper[t](&mut o) };
    *o +% v
}
