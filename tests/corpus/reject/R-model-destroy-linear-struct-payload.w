// corpus.md §5.K.197 R-model-destroy-linear-struct-payload ❌ R-Kinds: a `destruct` enum declared over a linear struct payload that has fields; unchecked, `destroy` reaches the struct and the linear monitor fires there, in Kernel W (`destroyDeep`) as in the interpreter
//~ ERROR R-Kinds @6
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
struct W: linear { t: Tok }
enum E: destruct { A(W), B }
fn main() -> Int {
    let e = A(W { t: Tok { n: 1 } });
    destroy e;
    0
}
