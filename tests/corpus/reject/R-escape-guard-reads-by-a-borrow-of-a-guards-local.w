// corpus.md §5.K.17 R-escape-guard-reads-by-a-borrow-of-a-guards-local ❌ R-Escape: a guard points an outer borrow at a local of its own, and the guard around it reads by it (R-Escape, decision 17129; found by the fuzzer, where the self-hosted checker halted)
//~ ERROR R-Escape @9
//~ UNCHECKED outcome
fn low[t: Throw]() -> Unit {
    let y = 2;
    let r = &y;
    { { t.throw("x") } on_abort {
        let x = 1;
        r = &x
    }
    } on_abort {
        let v = *r;
        ()
    };
    ()
}
fn main() -> Unit { () }

