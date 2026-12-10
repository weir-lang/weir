// corpus.md §5.J R-escape-gen-set-declared-result ❌ R-Escape: a borrow stored by `gen_set` into a pool node, read back by a callee whose result declares `{h}`, leaves its block (hole, decision 11853)
// The declared origin `{h}` carries what the pool gained from `gen_set` (R-Escape clause 2, R-Store clause 3). Accepted at 8c66da760, whose declared origins carried `h`'s origins alone.
//~ ERROR R-Escape @16
//~ UNCHECKED violation borrow-liveness
struct S: forget copy { r: &Int }
fn get[pn: Panic](h: Gen[_] S) -> &{h} Int { (*[pn] h).r }
fn main[al: Alloc, pn: Panic]() -> Int {
    let k = 1;
    let b = {
        let x = 5;
        let p = pool[al]();
        let h = gen_new(p, S { r: &k });
        let o = gen_set[pn](h, S { r: &x });
        let b = get[pn](h);
        destroy p;
        b
    };
    let z = 9;
    *b
}
