// corpus.md §5.W.16 A-const-borrow-literal ✅ W-Const clause 7: a borrow of a constant written in place, a literal, a negative one, an array, a struct or a variant of constants, is a static's, at the type the checker gives each literal (decision 16000)
// Each function returns the borrow of a constant its body writes: a `u8` array whose literals take their width from the result type, nested arrays, a struct holding a `const`, a variant with a negative payload, a nullary variant, a float. Value: 3 (byte) + 4 (nested) + 9 (struct) - 6 (variant) + 1 (`None`) + 1 (float) = 12.
// --- shared setup ---
struct P: forget copy { a: Int, o: Option<Int> }
const NINE: Int = 9;
// --- case ---
//~ OUTCOME value 12
fn bs() -> &Array[3] u8 { &[1, 2, 3] }
fn nested() -> &Array[2] Array[2] Int { &[[1, 2], [3, 4]] }
fn st() -> &P { &P { o: None<Int>, a: NINE } }
fn var() -> &Option<Int> { &Some<Int>(sub_proved(0, 6)) }
fn none() -> &Option<Int> { &None<Int> }
fn fl() -> &f64 { &fneg(0.5) }
fn main() -> Int {
    let bs = bs();
    let b = array_get(bs, 2usize);
    let nested = nested();
    let second = array_ref(nested, 1usize);
    let n = array_get(second, 1usize);
    let var = var();
    let v = match &*var { Some(x) => *x, None => 0 };
    let none = none();
    let z = match &*none { Some(x) => *x, None => 1 };
    let fl = fl();
    let f = if *fl < 0.0 { 1 } else { 0 };
    let st = st();
    from<u8, Int>(b) +% n +% (*st).a +% v +% z +% f
}
