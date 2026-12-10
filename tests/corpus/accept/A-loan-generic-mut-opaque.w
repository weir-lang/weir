// corpus.md §5.S.2 A-loan-generic-mut-opaque ✅ value 5: R-loan-generic-mut-callback's neighbour, a callee no code typed at the instantiation sees `T` through: the `&mut` handed at it writes nothing, so `t = &o` stays live across the call
// `take<T>` has no callback, `dyn` box or capability naming `T`, so it can only destroy `x` (`opaque`, `seen_tparams`): its parameter keeps the empty footprint (R-Footprint) and activating `&mut o` ends no loan (R-Loan clause 15, decision 6584).
//~ OUTCOME value 5
fn take<T>(x: T) -> Int { destroy x; 0 }
fn main() -> Int {
    let o = 5;
    let t = &o;
    let n = take<&mut Int>(&mut o);
    let m = *t;
    n +% m
}
