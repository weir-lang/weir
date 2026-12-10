// corpus.md §5.H.6 A-conform-handled ✅ R-Conform
// the throw is handled inside the clause
// --- shared setup ---
effect Config { tail op get(key: Str) -> Str; }
fn read_file[t: Throw](key: Str) -> Str { t.throw("missing") }
// --- case ---
//~ OUTCOME value "default"
handler Catch for Throw { raise throw(m: Str) { "default" } }
handler FileConfig for Config { tail get(key: Str) { with t = Catch { read_file[t](key) } } }
fn main() -> Str { with c = FileConfig { c.get("x") } }
//| handler FileConfig for Config {
//|     fn get(&self, key: &str) -> String { catch { read_file(key)? }.unwrap_or_default() }
//| }
