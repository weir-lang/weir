// corpus.md §5.S.2 A-loan-two-phase-repoint-new-referent ✅ value 2: `f(m, { m = &mut c; w = &*m; 0 }); *w`: the borrow of the new referent `c`, taken after the re-point, survives the call, which writes `b` where its reservation points (decision 8080)
// Base activated the reservation at `c` and rejected this; activation by the reservation accepts it, and nothing writes `c`.
//~ OUTCOME value 2
fn f(m: &mut Int, n: Int) -> Int { *m = 5; n }
fn main() -> Int {
    let b = 1;
    let c = 2;
    let d = 3;
    let m = &mut b;
    let w = &d;
    let r = f(m, { m = &mut c; w = &*m; 0 });
    r +% *w
}
