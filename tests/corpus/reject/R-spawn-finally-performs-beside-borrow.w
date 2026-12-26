// corpus.md §5.S.2 R-spawn-finally-performs-beside-borrow ❌ R-Spawn: a function writes what a `finally` it runs performs on its capability writes, beside the borrow of that it is handed
//~ ERROR R-Spawn @11
//~ UNCHECKED violation noalias
struct Node: forget copy { v: Int }
effect Go { tail op go() -> Unit; }
handler Set<r: region>(n: Ref[r] Node) for Go shared { tail go() { let n = self.n; n.v = 99 } }
handler Last[i: Go] for Go shared { tail go() { () } finally { i.go() } }
fn runs[i: Go](p: &Node) -> Int { let z = p.v; with g = Last[i] { () }; z +% p.v }
fn main[al: Alloc]() -> Int {
    let a = arena[al](); let y = alloc_ref(a, Node { v: 1 }); let p = &*y; let acc = 0;
    with i = Set(y) { acc = runs[i](p) };
    acc
}
