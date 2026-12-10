// corpus.md §5.H.2 A-tracked-no-peer ✅ holding peer references without dereferencing them during drop is fine, because `Ref` has no drop glue

// --- shared setup ---
struct Leaf: destruct { name: Str } drop { event("leaf") }
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
// --- case ---
// Holding peer references without dereferencing them in drop is fine; release row {Fs}.
//~ OUTCOME value ()
//~ TRACE close, leaf
struct PNode: destruct { peer: Ref[home] Leaf, fd: Int } drop[fs: Fs] { fs.close(self.fd) }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog {
        let t = tracked_arena[al]();
        let a = alloc_ref(t, Leaf { name: "a" });
        let n = alloc_ref(t, PNode { peer: a, fd: 7 });
        destroy t
    }
}
//| struct Node { peer: Option<Ref[t] Node>, file: File }
//| t.alloc_ref(Node { … });                                   // release row: {fs}
