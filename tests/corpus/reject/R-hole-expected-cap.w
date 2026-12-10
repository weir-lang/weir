// corpus.md §5.Y R-hole-expected-cap ❌ W-Hole
//
// `?todo: Int` types as `Int` and reports what the check holds at it: the expected type `Int` and the capabilities in scope, `al: Alloc` and `t: Throw<Str>`. The hole takes no edge, and the rest of `f` checks as if it were filled. Unchecked, the run reaches the hole (ill-formed).
//~ ERROR W-Hole @7
//~ UNCHECKED ill-formed
fn f[t: Throw](x: Int) -> Int {
    let n: Int = ?todo: Int;
    if x < n { t.throw("small") } else { x +% n }
}
fn main[t: Throw]() -> Int { f[t](1) }
//| fn f(x: Int) -> Int with Alloc, t: Throw { let n: Int = ?todo; if x < n { t.throw("small") } else { x + n } }
