// corpus.md §5.L.3 A-fact-nested-loop-head ✅ R-OverflowFact clause 6: a loop's head keeps of its entry's facts those each back edge entails, so nested loops whose branches write locals reach their fixpoint, and `x < 10` holds after them
// A bound a pass dropped left the weaker one its neighbours still gave; kept as the head's own, it weakened again at every pass, and the check of `turns` and `twice` did not end (backlog L70 item 267).
//~ OUTCOME value 22
fn turns(p: Int, q: Int) -> Int {
    let y = p +% q;
    let x = p;
    if p < 10 {
        for i in 0..q {
            if p == 5 { for k in 0..q { if y < p { x = 1 } else { () } } } else { () };
            y = i
        };
        add_proved(x, 1) +% y
    } else { 0 }
}
fn twice(p: Int, q: Int) -> Int {
    let y = p +% q;
    let x = p;
    loop {
        if p == 5 {
            loop { if y < p { x = 1 } else { () }; if q < 2 { () } else { break } }
        } else { () };
        if p == 47 { y = 6 } else { y = 0 };
        if q < 1 { () } else { break }
    };
    y +% x
}
fn main() -> Int { turns(5, 3) +% turns(9, 4) +% twice(5, 3) +% turns(12, 1) }
