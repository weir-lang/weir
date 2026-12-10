// corpus.md §5.T R-match-cont-one-arm ❌ R-Linear
//~ ERROR R-Linear @9
//~ UNCHECKED violation resume
enum E: forget { A, B }
effect Park { once op park() -> Unit; }
handler S for Park {
    once park() cont k {
        let e = B;
        match e { A => resume k(()), B => () }
    }
}
fn main() -> Unit { with p = S { p.park() } }
