// corpus.md §5.W.8 R-closure-names-moved ❌ W-Move: a closure reads, or refills, a local moved out before it is written; nothing says the local is not in scope
//~ ERROR W-Move @9
//~ ERROR W-Move @14
struct D: destruct { v: Int } drop { () }

fn reads(b: D) -> Int {
    destroy b;
    let g = || -> Int {
        b.v };
    g()
}
fn refills(b: D) -> Int {
    destroy b;
    let g = || -> Unit { b = D { v: 2 }; };
    1
}

fn main() -> Int { reads(D { v: 1 }) +% refills(D { v: 1 }) }
