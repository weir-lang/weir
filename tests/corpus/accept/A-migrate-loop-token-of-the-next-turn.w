// corpus.md §5.K.207 A-migrate-loop-token-of-the-next-turn ✅ R-Migrate: a loop under a `strict` migrating executor makes an arena each turn after it suspends: the token of a turn's arena is not held at the next turn's suspension
// Value 9.
//~ OUTCOME value 9
struct N: forget { x: Int }
fn turns[io: Io portable, al: Alloc portable]() -> Int {
    let sum = 0;
    let i = 0;
    loop {
        if i == 3 { break } else { () };
        io.readable();
        let a = arena[al]();
        let v = with a { new[a.alloc] N { x: i +% 2 } };
        sum = sum +% v.x;
        destroy v;
        i = i +% 1
    };
    sum
}
fn main[al: Alloc]() -> Int { with io = WorkStealing { turns[io, al]() } }
