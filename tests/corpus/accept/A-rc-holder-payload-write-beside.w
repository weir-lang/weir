// corpus.md §5.S.6 A-rc-holder-payload-write-beside ✅ value 1: a payload field written in place beside `s = &(*c).k` writes no holder: the holder loan freezes nothing past the handle (decision 7820)
//~ OUTCOME value 1
struct P: forget { k: Int, j: Int }
fn main[al: Alloc]() -> Int {
    let c = rc[al](P { k: 1, j: 2 });
    let s = &(*c).k;
    (*c).j = 5;
    let v = *s;
    destroy[al] c;
    v
}
