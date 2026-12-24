// corpus.md §5.L.4 A-closure-fact-lent-copy ✅ R-closure-fact-lent-nested's neighbour: the closure tests its own copy of the lent local, or a local nothing lent, and the test holds past the write
//~ OUTCOME value 2
fn need(n: usize) -> Int requires n < 4 { 1 }
fn ap(f: fn() -> Int) -> Int { f() }

fn main() -> Int {
    let i = 0usize;
    let k = 3usize;
    let r = &mut i;
    ap(|| -> Int {
        let j = i;
        if j < 4usize { *r = 9usize; need(j) } else { 0 }
    }) +% ap(|| -> Int { if k < 4usize { *r = 9usize; need(k) } else { 0 } })
}
