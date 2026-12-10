// corpus.md §5.K.197 R-model-destroy-linear-enum-payload ❌ R-Kinds: a `destruct` enum declared over a linear enum payload; unchecked, `destroy` reaches the inner enum and the linear monitor fires there, in Kernel W (`destroyDeep` of an enum) as in the interpreter
//~ ERROR R-Kinds @6
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: linear { A(Tok), B }
enum F: destruct { C(E), D }
fn main() -> Int {
    let f = C(A(Tok { n: 1 }));
    destroy f;
    0
}
