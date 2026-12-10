// corpus.md §5.K.1 R-fix-move ❌ R-NoMove A `fix` struct value cannot be moved after it is constructed


//~ ERROR R-NoMove @6
struct Pinned: forget fix { n: Int }
fn main() -> Int { let p = Pinned { n: 1 }; let q = p; q.n }
//| struct Pinned: forget fix { n: Int }
//| let p = Pinned { n: 1 }; let q = p;
