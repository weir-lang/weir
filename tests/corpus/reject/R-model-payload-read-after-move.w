// corpus.md §5.K.197 R-model-payload-read-after-move ❌ R-Escape: a payload borrow of a `match &e` read after the arm moves `e` out; unchecked, the object-liveness monitor fires at the read, in Kernel W (`locVal`'s payload place over an emptied cell) as in the interpreter
//~ ERROR R-Escape @8
//~ UNCHECKED violation object-liveness
struct T: forget { n: Int }
enum E: forget { A(T), B }
fn main() -> Int {
    let e = A(T { n: 3 });
    match &e { A(x) => { let f = e; x.n }, B => 0 }
}
