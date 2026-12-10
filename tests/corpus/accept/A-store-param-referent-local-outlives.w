// corpus.md §5.O.2 A-store-param-referent-local-outlives ✅ R-store-param-referent-block-dies's neighbour: `x` is declared in the arm, so the read through the referent comes before its scope ends, and the arm's end is reached only by a dead path
// Decision 3664. The inner block ends only `q`; `x`'s scope, the arm, ends where the path has halted, which no scope end judges (R-Escape clause 13). Value 0, or a halt.
//~ OUTCOME value 0
fn f[pr: Process](p: &mut &Int, c: Bool) -> Int {
    if c {
        let x = 5;
        {
            let q = &mut *p;
            *q = &x;
        };
        let v = **p;
        pr.abort()
    } else {
        0
    }
}
fn main[pr: Process]() -> Int {
    let z = 1;
    let r = &z;
    f[pr](&mut r, coin())
}
