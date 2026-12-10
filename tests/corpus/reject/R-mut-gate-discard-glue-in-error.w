// corpus.md §5.K.196 R-mut-gate-discard-glue-in-error ❌ R-Kinds: a linear `G` declaring a destructor is R-Kinds once; `discard` of an `Array[1] G` and of a `Mutex[G]` reads what the element owns below itself, as `discard` of a `G` would, so the refused destructor adds no R-Linear (R-Linear clause 5)
// (kills `src/check/index.rs:1236:13: delete match arm Ty::Mutex(t) | Ty::Array(_, t) in Index<'p>::discard_loses`, as of c44e5395, under which the array and the mutex counted `G`'s own glue: R-Linear @8, @10)
//~ ERROR R-Kinds @5
//~ UNCHECKED violation explicit-drop
struct G: linear { n: Int } drop { () }
fn main() -> Int {
    let a = [G { n: 1 }];
    discard a;
    let m = mutex(G { n: 2 });
    discard m;
    0
}
