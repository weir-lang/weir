// corpus.md §5.G A-loop-one-round-inner-continue ✅ R-NoAmbient clause 4: a `continue` of a loop inside is none of the `loop` around it, which runs once and performs no `diverge`: of a counted `for`, by its own label where that hides the outer one, and of a field loop
//~ OUTCOME value 9
struct P: forget { a: Int, b: Int }
fn next(n: &mut Int) -> Bool within realtime { *n = *n +% 1; *n < 3 }

fn own(n: &mut Int) -> Int within realtime {
    loop { for i in 0usize..3usize { if next(n) { continue } else { () } }; break 2 }
}
fn hidden(n: &mut Int) -> Int within realtime {
    loop 'a { for 'a i in 0usize..3usize { if next(n) { continue 'a } else { () } }; break 3 }
}
fn fielded(n: &mut Int) -> Int within realtime {
    loop { comptime for f in fields<P>() { if next(n) { continue } else { () } }; break 4 }
}

fn main() -> Int { let n = 0; own(&mut n) +% hidden(&mut n) +% fielded(&mut n) }
