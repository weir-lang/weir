// corpus.md §5.K.207 A-escape-dead-block-value ✅ the value of a block that no path reaches the end of borrows a local of the block
// No value comes of code past an op that never returns. (decision 16728).
//~ OUTCOME value 7
handler Catch for Throw { raise throw(m: Str) { 7 } }
fn f[c: Throw]() -> &Int { c.throw("m"); { let t = 3; &t } }
fn main() -> Int { with c = Catch { let r = f[c](); *r } }
