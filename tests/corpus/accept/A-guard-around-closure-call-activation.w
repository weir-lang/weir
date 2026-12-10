// corpus.md §5.K.71 A-guard-around-closure-call-activation ✅ R-Owner: a guard inside `with frame`, around a call by name of `h` written outside it, allocates through `frame.alloc` at the abort inside `h`'s body
// The mutation fuzzer's checker panic (`WEIR_MUT_SEED=20261107` mutant 1194785 of A-closure-cap-unregioned-beside-alloc, `op-kind > stmt-guard@write > clause-kind`), made well-formed. `h`'s body runs with its literal's activations, none (W-ClosureBorrow clause 4), and the guard, run there, is cut back to its own site's, which hold `frame`: the mark kept their count, longer than the body's list. Trace `guard`, value 0.
//~ OUTCOME value 0
//~ TRACE guard
effect E { fallible op get() -> Int; }
handler F for E { fallible get() { abort(0) } }
struct B: forget { v: Int }
fn both[e: E, a: Alloc](x: Int) -> Int { let b = new[a] B { v: x }; destroy[a] b; e.get() }
fn grab[a: Alloc](x: Int) -> Int { let b = new[a] B { v: x }; let v = b.v; destroy[a] b; v }
fn main[al: Alloc]() -> Int {
    with e = F {
        let h = for<r: region>[e: E, a: Alloc[r]] || -> Int { both[e, a](1) };
        let frame = arena[al]();
        with frame {
            h[e, frame.alloc]() on_abort { let y = grab[frame.alloc](2); event("guard"); }
        }
    }
}
