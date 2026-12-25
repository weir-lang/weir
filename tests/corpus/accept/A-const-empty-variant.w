// corpus.md §5.W.16 A-const-empty-variant ✅ W-Const: a `const` written as a variant that holds nothing may have a type that owns

// `None` holds nothing, so `NONE` owns nothing whatever its type could (W-Const clause 1): each use is a new `None`, which is moved and dropped as any other is. Value 0 + 41 + 0 = 41.
struct Item: forget copy { n: Int }
//~ OUTCOME value 41
const NONE: Option<Box[heap] Item> = None<Box[heap] Item>();
fn held[a: Alloc[heap]](o: Option<Box[heap] Item>) -> Int {
    match o { Some(b) => unbox[a](b).n, None => 0 }
}
fn main[a: Alloc[heap]]() -> Int {
    let first = held[a](NONE);
    first +% held[a](Some<Box[heap] Item>(new[a] Item { n: 41 })) +% held[a](NONE)
}
