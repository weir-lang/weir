// corpus.md §5.L.3 R-fact-nested-loop-head ❌ R-OverflowFact clause 6: A-fact-nested-loop-head's neighbour: `y < 10` holds where the loops are entered and not on the back edge, so it does not hold after them
//~ ERROR R-OverflowFact @12
//~ UNCHECKED violation arith
fn turns(p: Int, q: Int) -> Int {
    let y = p;
    let x = p;
    if p < 10 {
        for i in 0..q {
            if p == 5 { for k in 0..q { if y < p { x = 1 } else { () } } } else { () };
            y = i
        };
        add_proved(y, 9223372036854775798) +% x
    } else { 0 }
}
fn main() -> Int { turns(5, 20) }
