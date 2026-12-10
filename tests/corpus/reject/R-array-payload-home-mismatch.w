// corpus.md §5.W.25 R-array-payload-home-mismatch ❌ W-Type, R-Home, R-DropRow: only the first element of an array payload fixes an unplaced literal's home (R-Home clause 10), and only its regions; a later element or a later field in another region is outside it (clause 11), also where the first element is in a glue's own `home` or an earlier field fixed the home (decision 4780)
// `G`'s glue gives `T` its own box, in its `home`, and then one in `heap`; `later` boxes its second element in the arena `a` after the first fixed `_`; `field` gives a boxed field in `a` after the array fixed `_`; `before` gives the array after a boxed field fixed `a`, where the expected element type names no `home`; `other`'s first element is no box, so its home stays unfixed and its `destroy` finds no `Free`.
//~ ERROR W-Type @12
//~ ERROR W-Type @20
//~ ERROR R-Home @28
//~ ERROR W-Type @37
//~ ERROR W-Type @44
//~ ERROR R-DropRow @45
struct T: destruct { c: Array[2] Box[home] Int }
struct G: destruct { b: Box[home] Int } drop[f: Free[home], al: Alloc[heap]] {
    let b = self.b;
    let t = T { c: [b, new[al] (2)] };
    destroy t;
}
struct One: destruct { c: Array[1] Box[home] Int }
struct Both: destruct { c: Array[2] Box[home] Int, b: Box[home] Int }
fn later[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let h = T { c: [new[al] (2), new[a.alloc] (3)] };
        destroy h;
    };
    1
}
fn field[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let h = Both { c: [new[al] (2), new[al] (3)], b: new[a.alloc] (1) };
        destroy h;
    };
    2
}
fn before[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let h = Both { b: new[a.alloc] (1),
            c: [new[al] (2), new[al] (3)] };
        destroy h;
    };
    3
}
fn other() -> Int {
    let h = One { c: [
        7] };
    destroy h;
    4
}
fn main[al: Alloc]() -> Int {
    let a = arena[al]();
    with a {
        let g = G { b: new[a.alloc] (1) };
        destroy g;
    };
    later[al]() +% field[al]() +% before[al]() +% other()
}
//~ UNCHECKED violation region-identity
