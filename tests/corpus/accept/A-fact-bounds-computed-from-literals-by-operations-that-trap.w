// corpus.md §5.K.208 A-fact-bounds-computed-from-literals-by-operations-that-trap ✅ the same of the forms that ask a `Panic`
// Found by breaking the self-hosted check: with a mutant of `operation` (value.weir) it told otherwise, and no other case showed it.
//~ OUTCOME value 0
fn f[p: Panic](i: usize) -> Int {
    let a: Array[8] Int = array_repeat(0, 8);
    let r = if i < add[p](4usize, 4usize) { array_get(&a, i) } else { 0 };
    let r = if i < sub[p](12usize, 4usize) { array_get(&a, i) } else { r };
    let r = if i < mul[p](4usize, 2usize) { array_get(&a, i) } else { r };
    let r = if i < div[p](16usize, 2usize) { array_get(&a, i) } else { r };
    let r = if i < rem[p](18usize, 10usize) { array_get(&a, i) } else { r };
    let r = if i < shl[p](1usize, 3u32) { array_get(&a, i) } else { r };
    let r = if i < shr[p](64usize, 3u32) { array_get(&a, i) } else { r };
    r
}
fn main[p: Panic]() -> Int { f[p](1usize) }
