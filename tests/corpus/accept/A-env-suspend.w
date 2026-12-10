// corpus.md §5.C A-env-suspend ✅ the S-instance of `map` is selected


//~ OUTCOME value 4
fn map(n: Int, f: fn(Int) -> Int) -> Int { f(n) }
fn main() -> Int { with io = LocalExecutor { map(3, |u: Int| -> Int { io.readable(); u +% 1 }) } }
//| map(urls, |u| http.get(u))
