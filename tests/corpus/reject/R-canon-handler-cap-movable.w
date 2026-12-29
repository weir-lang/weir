// corpus.md §5.K.17 R-canon-handler-cap-movable ❌ R-Canon: a canonical handler asks its capability to be `movable`, which no installation promises (R-Canon clause 3, decision 17058)
//~ ERROR R-Canon @19
//~ UNCHECKED outcome
effect Test<Self_> {
    fallible op test(__self: &Self_, i: Int) -> Bool row { Panic };
}
struct Clo: forget copy {
    n: Int
}
handler CloTest[p: Panic movable] for Test<Clo> {
    fallible test(__self: &Clo, i: Int) {
        if i > 1 {
            p.panic("oob")
        } else {
            i == __self.n
        }
    }
}
canon Test<Clo> = CloTest;
fn main() -> Bool { false }
