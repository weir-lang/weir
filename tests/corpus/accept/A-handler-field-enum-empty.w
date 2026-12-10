// corpus.md §5.T A-handler-field-enum-empty ✅ A handler field of an enum type that may hold a continuation starts fresh with `Empty` and is consumed in `finally`
//~ OUTCOME value 0
enum MaybeK: linear { Full(Cont[Int, once]), Empty }
effect Ask { once op ask() -> Int; }
handler Stash(m: MaybeK) for Ask {
    once ask() cont k {
        cancel k;
        0
    }
    finally {
        let cur = self.m;
        match cur { Full(c) => resume c(5), Empty => 5 };
        ()
    }
}
fn main() -> Int { with s = Stash(Empty) { s.ask(); 5 } }
