// corpus.md §5.K.17 R-closure-guard-moves-captured-past-an-abort ❌ W-Move: a guard past an abort in a closure moves what the closure captured: code that no path reaches is judged too (W-Move clauses 2 and 3, decision 17129; found by the fuzzer)
//~ ERROR W-Move @19
//~ UNCHECKED outcome
struct P: forget { x: Int }
struct Q: forget { x: Int }
fn eat(q: Q) -> Int { q.x }
handler Catch for Throw {
    raise throw(m: Str) { 0 }
}
fn main[a: Alloc]() -> Int {
    let b = new[a] P { x: 1 };
    let s = 0;
    let r = &s;
    let v = with c = Catch {
        let m = Q { x: 2 };
        let f = |k: Bool| -> Unit {
            c.throw("x");
            c.throw("x") on_abort {
                eat(m);
            }
        };
        f(false);
        *r
    };
    destroy b;
    v
}
