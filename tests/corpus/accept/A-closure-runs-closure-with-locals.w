// corpus.md §5.K.207 A-closure-runs-closure-with-locals ✅ a closure whose own closure calls one of the code around both, which has a local
// What a closure captures is of the code around it: a local of a body that runs in it is that body's. (decision 16727).
//~ OUTCOME value 1
fn main() -> Int {
    let a = || -> Int { let y = 1; y };
    let b = || -> Int { let c = || -> Int { a() }; c() };
    b()
}
