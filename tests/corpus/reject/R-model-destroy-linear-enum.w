// corpus.md §5.K.197 R-model-destroy-linear-enum ❌ R-Linear: `destroy` of a linear enum, which has no destructor; unchecked, the linear monitor fires at the `destroy`, in Kernel W (`destroyV` of an enum) as in the interpreter
//~ ERROR R-Linear @8
//~ UNCHECKED violation linear
struct Tok: linear { n: Int }
enum E: linear { A(Tok), B }
fn main() -> Int {
    let e = A(Tok { n: 1 });
    destroy e;
    0
}
