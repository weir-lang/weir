// corpus.md §5.V R-throw-cont-payload ❌ R-ContCapture
// A continuation `k` passed through `Throw<Cont[Unit, once]>` crosses an op boundary, so the `raise` clause receives `e` with `Owner::Foreign` and `resume e(())` is rejected (R-ContCapture; cont-capture monitor when `e` is resumed after the inner block local `x` ended).
//~ ERROR R-ContCapture @6
//~ UNCHECKED violation cont-capture
effect Park { once op park() -> Unit; }
handler CatchK for Throw<Cont[Unit, once]> { raise throw(e: Cont[Unit, once]) { resume e(()) } }
handler H[t: Throw<Cont[Unit, once]>] for Park { once park() cont k { t.throw(k) } }
fn main() -> Unit {
    with t = CatchK {
        let x = 5;
        with p = H[t] { let r = &x; p.park(); let y = *r; () }
    }
}
