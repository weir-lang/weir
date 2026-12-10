// corpus.md §5.K.154 A-walk-memo-glue-cycle ✅ R-DropRow: R-walk-memo-glue-cycle with a `Free[home]` for `D`'s glue, which frees what the `G<Int>` it destroys holds
// (found by mutation: `WEIR_MUT_SEED=1`, mutant 837905 of R-walk-memo-declared-field, `write-insert > ty@nest-field > assign-to-replace@destroy`; the checker overflowed its stack) The glue of `D<G<Int>>` takes `f` at the destroy, `k`'s `Free[heap]`, and destroys its `G<Int>` with it: that destruction reaches `D<G<Int>>` again with the same `f`, and that check is the one in progress.
//~ OUTCOME value 1
struct X<T>: destruct {
    y: Box[home] G<G<Int>[home]>[home],
}

struct Y<T>: destruct {
    x: Box[home] X<T>[home],
    t: T,
}

struct D<T>: destruct {
    y: Y<T>[home],
} drop[f: Free[home]] {
    let n = None<T>();
    destroy n;
}

struct G<T>: destruct {
    a: D<T>[home],
    b: X<T>[home],
}

fn k[f: Free[heap]](g: G<Int>[heap]) -> Int {
    destroy g;
    0
}

fn main() -> Int { 1 }
