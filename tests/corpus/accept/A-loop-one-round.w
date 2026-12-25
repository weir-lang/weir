// corpus.md §5.G A-loop-one-round ✅ a `loop` whose body ends in a way out in each branch, with no `continue` of it, runs once and performs no `diverge`: code within `realtime` holds one, with a `continue` of a counted `for` around it (R-NoAmbient clause 4)

//~ OUTCOME value 7
fn pick(o: Option<Int>, k: Int) -> Int within realtime {
    loop 'a {
        match o {
            Some(x) => { if x > k { break 'a x } else { () } },
            None => (),
        };
        break 'a 1
    }
}

fn sum(n: usize) -> Int within realtime {
    let s = 0;
    for 'f i in 0usize..n {
        loop {
            if i == 1usize { continue 'f } else { () };
            s = s +% 1;
            if i == 2usize { break } else { match Some<usize>(i) { Some(_) => { break }, None => { return 0 } } }
        }
    };
    s
}

fn main() -> Int { pick(Some<Int>(4), 3) +% pick(Some<Int>(3), 3) +% sum(3usize) }
