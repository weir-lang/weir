// corpus.md §5.W.5 R-polyrec-enum-by-value ❌ W-Type: an enum reaching itself at ever larger arguments by value
// Found by mutation (the checker hung in `may_write_through`, which substitutes type arguments): W-Type rejects it, and the walk gives up past 64 instantiations.
//~ ERROR W-Type @5
//~ ERROR W-Type @7
enum L<T: forget>: destruct {
    Nil,
    Cons(T, L<Option<T>>),
}

fn len<T: forget copy>(l: L<T>) -> Int {
    match l {
        Nil => 0,
        Cons(x, r) => 1,
    }
}

fn main() -> Int { len<Int>(Nil<Int>()) }
