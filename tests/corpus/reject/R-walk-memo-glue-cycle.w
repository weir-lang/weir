// corpus.md §5.K.154 R-walk-memo-glue-cycle ❌ R-DropRow: a glue instance whose destroyed argument holds a value whose glue destroys that argument again is checked once
// (found by mutation: `WEIR_MUT_SEED=1`, mutant 837905 of R-walk-memo-declared-field, `write-insert > ty@nest-field > assign-to-replace@destroy`; the checker overflowed its stack) `D<T>`'s glue destroys a `T` (`n: Option<T>`), so destroying `G<Int>` runs `D<Int>`'s glue, which destroys an `Int`, and `X<Int>`'s box of `G<G<Int>>`, which runs `D<G<Int>>`'s glue, which destroys a `G<Int>`: that destruction reaches `D<G<Int>>` again, with the same capabilities, and is the check in progress (R-DropRow clause 16). It frees `G<Int>`'s boxes in `heap`, and `D`'s glue has no capability to free them with.
//~ ERROR R-DropRow @26
struct X<T>: destruct {
    y: Box[home] G<G<Int>[home]>[home],
}

struct Y<T>: destruct {
    x: Box[home] X<T>[home],
    t: T,
}

struct D<T>: destruct {
    y: Y<T>[home],
} drop {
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
