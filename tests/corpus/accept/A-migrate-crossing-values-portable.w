// corpus.md §5.K.13 A-migrate-crossing-values-portable ✅ R-Migrate: the neighbours of R-migrate-with-value-crosses, R-migrate-resume-value-crosses and R-migrate-abort-payload-crosses with portable values: an `Int` returned from a body that suspended on `WorkStealing`, handed in by a `strict` clause's `resume` and carried by a `raise` op out past the `with` (decision 13651)

effect G { once op get() -> Int; }
handler Gs for G shared strict { once get() cont k { migrate(); resume k(1) } }
effect T { raise op t(x: Int) -> Int; }
handler Tk for T { raise t(x: Int) { x } }
fn main() -> Int {
    let a = with io = WorkStealing { io.readable(); 1 };
    let b = with g = Gs { g.get() };
    let c = with t = Tk { with io = WorkStealing { io.readable(); t.t(1) } };
    a +% b +% c
}
