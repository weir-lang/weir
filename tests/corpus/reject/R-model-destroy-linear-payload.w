// corpus.md §5.K.197 R-model-destroy-linear-payload ❌ R-Kinds: a `destruct` enum declared over a linear payload; unchecked, `destroy` reaches the payload and the linear monitor fires there, in Kernel W (`destroyDeep` of an object) as in the interpreter
//~ ERROR R-Kinds @5
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: destruct { A(Tok), B }
fn main() -> Int {
    let e = A(Tok { n: 1 });
    destroy e;
    0
}
