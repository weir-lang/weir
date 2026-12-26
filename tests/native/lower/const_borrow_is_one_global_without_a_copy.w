// W-Const clause 7: every borrow of one `const`, by any function, is the address of one read-only
// global, and unoptimised code copies the table nowhere; an array literal of constants has a global
// of its own.
// Replaces tests/native.rs `const_borrow_is_one_global_without_a_copy`.
const TABLE: Array[4] Int = [31, 41, 59, 26];
fn whole() -> &Slice Int { array_view(&TABLE) }
fn one(i: usize) -> &Int requires i < 4 { array_ref(&TABLE, i) }
fn written() -> &Array[2] Int { &[77, 78] }
fn main() -> Int {
    let w = whole();
    let o = one(1usize);
    let l = written();
    wrap<usize, Int>(w.len) +% *o +% array_get(l, 0usize)
}

//> outcome: value 122
//> trace:
