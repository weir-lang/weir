// corpus.md §5.K.62 R-closure-abort-guards-store-then-end ❌ R-Loan: a closure's inner guard stores `&b.x` into captured `r` and its outer guard then replaces `b`, both on the abort path of a throw; `*r` is read past the `with`
// The body never ends normally, so its summary read what `r` holds off a dead exit and kept the stored loan live (decision 717); every exit counts now, its abort exits too, where `r` holds the loan's dead generation (decision 725). Accepted at c13cfa0e (found by the mutation fuzzer in decision 724's gate run, WEIR_MUT_SEED=12, `stmt-closure > assign-to-replace` on R-guard-inner-store-replace-use-after). Object-liveness monitor.
//~ ERROR R-Loan @19
//~ UNCHECKED violation object-liveness
struct P: forget { x: Int }
handler Catch for Throw { raise throw(m: Str) { () } }
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    with c = Catch {
        let f = || -> Unit {
            c.throw("x") on_abort { let o = replace(&mut r, &b.x); forget o; } on_abort {
                let m = replace(&mut b, new[a] P { x: 2 }); destroy m;
            };
        };
        f();
    };
    let v = *r;
    destroy b;
    v
}
