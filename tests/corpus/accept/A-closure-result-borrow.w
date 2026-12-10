// corpus.md §5.K.6 A-closure-result-borrow ✅ R-Escape

// Borrows returned through a function keep their origin `outer`. A borrow returned through a function keeps its origin `outer`, which outlives every use.
//~ OUTCOME value 10
fn id(x: &Int) -> &Int { x }
fn main() -> Int {
    let outer = 5;
    let a = id(&outer);
    let b = id(a);
    *a +% *b
}
