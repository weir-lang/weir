// corpus.md §5.K.4 A-comparisons-side-by-side ✅ W-Name a comparison `a < b` in a list before a `>` one is no type argument list where its name or itself is in parentheses, in an argument list, an array, a struct literal and a `match` arm

//~ OUTCOME value 5
// Without the parentheses `a < b, c > (d)` reads as the type arguments of `a`; before a literal or a name, `c > 2`, it does not.
struct Both: forget copy { p: Bool, q: Bool }
enum Side: forget copy { L, R }
fn both(p: Bool, q: Bool) -> Int { if p { if q { 1 } else { 0 } } else { 0 } }
fn pick(s: Side, a: Int, b: Int, c: Int) -> Bool { match s { L => (a < b), R => c > (a +% b) *% 2, } }
fn main() -> Int {
    let a = 1;
    let b = 2;
    let c = 9;
    let xs = [(a < b), c > { b }];
    let s = Both { p: ((a) < b), q: c > (a +% b) *% 2 };
    let t = both((a < b), c > (a +% b) *% 2) +% both(a < b, c > 2) +% both(array_get(&xs, 0usize), array_get(&xs, 1usize));
    t +% both(s.p, s.q) +% both(pick(L, a, b, c), pick(R, a, b, c))
}
