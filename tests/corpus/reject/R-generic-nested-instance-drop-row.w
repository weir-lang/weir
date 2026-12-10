// corpus.md §5.V R-generic-nested-instance-drop-row ❌ R-DropRow
//~ ERROR R-DropRow @10
// Destroying `W<W<D>>` runs `D`'s glue through the inner instance `W<D>`, whose row needs `Fs` (R-DropRow).
//~ UNCHECKED violation ambient
effect Fs { tail op close(fd: Int) -> Unit; }
struct D: destruct { x: Int } drop[fs: Fs] { fs.close(self.x) }
struct W<T>: destruct { v: T }
fn main() -> Int {
    let w = W<W<D>> { v: W<D> { v: D { x: 1 } } };
    destroy w;
    0
}
