// corpus.md §5.J A-envelope-handed-on-within ✅ R-Envelope: a callback handed as `within names only {Net}` is handed on as `within names except {Log}`, which admits it, and performs `Net`
// The closure carries each envelope it is handed as, the tightest kept (R-Envelope clause 12, decision 7110): both admit `Net.get`, so neither call (`inner`'s, `outer`'s own) is a violation. Value 3.
//~ OUTCOME value 3
effect Net { tail op get(k: Int) -> Int; }
effect Log { tail op log(k: Int) -> Unit; }
handler N for Net { tail get(k: Int) { k } }
fn inner(f: fn(Int) -> Int within names except {Log}) -> Int { f(1) }
fn outer(g: fn(Int) -> Int within names only {Net}) -> Int { inner(g) +% g(2) }
fn main() -> Int { with net = N { outer(|t: Int| -> Int { net.get(t) }) } }
