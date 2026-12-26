// Replaces tests/native.rs `tracked_rc_extern_shield_differential`.
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { if fd == 1 { event("close1") } else { event("close2") } } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct Leaf: destruct { tag: Str } drop { event(self.tag) }
fn main[alloc: Alloc]() -> Int {
    with fs = FsLog {
        let t = tracked_arena[alloc]();
        let a = alloc_ref(t, Leaf { tag: "first" });
        let f1 = alloc_ref(t, File { fd: 1 });
        let b = alloc_ref(t, Leaf { tag: "second" });
        let f2 = alloc_ref(t, File { fd: 2 });
        let v = f1.fd +% f2.fd;
        destroy[fs] t;
        event("after_release");
        v
    }
}

//> outcome: value 3
//> trace: close2, second, close1, first, after_release
