// corpus.md §5.K.206 R-handout-once-clause-return-not-op-result ❌ R-Escape, R-HandOut: a `once` clause's value goes to the `with`, not to the perform site, so the op's declared result origin `{x}` does not judge it; only its tail-like clauses' values are op results
// The `return y` hands the perform site's frame to the `with` (R-Escape, R-HandOut at line 8); the tail `self.r` borrows what the instance was given, which outlives the `with`. Judged against `&{x}` as an op result, the tail would also be R-HandOut at line 10 (decision 10861; kills `&& -> ||` in `Checker::check_clause`'s `matches!(cl.kind, Kind::Tail | Kind::Fallible) && !iflow.dead`).
//~ ERROR R-Escape @8
//~ ERROR R-HandOut @8
effect Pick { once op pick(x: &Int, y: &Int) -> &{x} Int; }
handler P(r: &Int) for Pick {
    once pick(x: &Int, y: &Int) cont k {
        if *y > 0 { cancel k; return y } else { () };
        cancel k;
        self.r
    }
}
fn main() -> Int {
    let a = 1;
    let b = 2;
    let w = with p = P(&b) { p.pick(&a, &b) };
    *w
}
