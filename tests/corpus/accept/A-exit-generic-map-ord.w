// corpus.md §5.N A-exit-generic-map-ord ✅ Generic `map` with an `Ord<T>` capability
// `map_clamp<T: copy>[o: Ord<T>]` maps `f` over a generic `Triple<T>` and clamps each mapped element into `[lo, hi]` using the capability-passed `o: Ord<T>` (design §3.5, roadmap WP4, WP6).
//~ OUTCOME value 26
//~ TRACE cmp, cmp, cmp, cmp, cmp
effect Ord<T> { tail op cmp(a: &T, b: &T) -> Int; }
handler IntOrd for Ord<Int> {
    tail cmp(a: &Int, b: &Int) { event("cmp"); *a -% *b }
}

struct Triple<T: copy>: forget copy { a: T, b: T, c: T }

fn clamp<T: copy>[o: Ord<T>](x: T, lo: T, hi: T) -> T {
    if o.cmp(&x, &lo) < 0 {
        lo
    } else if o.cmp(&x, &hi) > 0 {
        hi
    } else {
        x
    }
}

pub fn map<T: copy, U: copy>(xs: Triple<T>, f: fn(T) -> U) -> Triple<U> {
    Triple<U> { a: f(xs.a), b: f(xs.b), c: f(xs.c) }
}

pub fn map_clamp<T: copy>[o: Ord<T>](xs: Triple<T>, lo: T, hi: T, f: fn(T) -> T) -> Triple<T> {
    let ys = map<T, T>(xs, f);
    Triple<T> {
        a: clamp<T>[o](ys.a, lo, hi),
        b: clamp<T>[o](ys.b, lo, hi),
        c: clamp<T>[o](ys.c, lo, hi),
    }
}

fn main() -> Int {
    let xs = Triple<Int> { a: 1, b: 5, c: 20 };
    let ys = with o = IntOrd {
        map_clamp<Int>[o](xs, 4, 15, |x: Int| -> Int { x +% 2 })
    };
    ys.a +% ys.b +% ys.c
}
//| effect Ord<T> { fn cmp(a: &T, b: &T) -> Ordering; }
//| fn map_clamp<T: Copy>(xs: Triple<T>, lo: T, hi: T, f: impl Fn(T) -> T) -> Triple<T> with Ord<T>
