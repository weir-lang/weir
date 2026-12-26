// corpus.md §5.K.208 R-drop-row-destroyed-twice-is-one-fault-each ❌ R-DropRow, W-Move: no `Fs` serves the first `destroy`; the second is of a moved value, whose glue runs nowhere, and is told of that alone
// Found by breaking the self-hosted check: with a mutant of `destroy` (call.weir) it told otherwise, and no other case showed it.
//~ ERROR R-DropRow @11
//~ ERROR W-Move @12
//~ UNCHECKED violation ambient
effect Fs {}
struct File: destruct { fd: Int } drop[fs: Fs] {}
enum E: destruct { Open(File) }
fn main() -> Int {
    let e = Open(File { fd: 1 });
    destroy e;
    destroy e;
    0
}
