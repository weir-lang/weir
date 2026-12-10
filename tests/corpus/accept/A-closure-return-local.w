// corpus.md §5.U A-closure-return-local ✅ R-Escape
//~ OUTCOME value 17

// `return` inside a closure returns from the closure, not from the enclosing function.
fn apply(f: fn(Int) -> Int, x: Int) -> Int { f(x) +% 10 }
fn main() -> Int {
    let f = |x: Int| -> Int {
        if x > 0 { return x +% 2 } else { 0 }
    };
    apply(f, 5)
}
