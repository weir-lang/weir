// corpus.md §5.W.27 R-export-handle-not-portable ❌ R-ExportHandle, R-Par: C may have two threads in exports that borrow one handle's value, so a value that is not portable is none C keeps
// The two branches stand for a host's threads: each has the export that takes `&Held` write through its raw pointer.
//~ ERROR R-ExportHandle @6
//~ ERROR R-Par @13
//~ UNCHECKED violation data-race
export "C" struct Held: forget { p: Ptr[heap] Int, on: Bool }
fn held_new[a: Alloc[heap]]() -> Held { let n = alloc_raw<Int>[a](1usize); unsafe { ptr_write(n, 7); Held { p: n, on: true } } }
export "C" fn held_bump(h: &Held) -> Int { unsafe { ptr_write(h.p, ptr_read(h.p) +% 1); ptr_read(h.p) } }
effect Host { tail op run() -> Int; }
handler Threaded[th: Threads, a: Alloc[heap]] for Host shared cross {
    tail run() {
        let h = held_new[a]();
        par[th] i in 0..2 {
            let v = held_bump(&h);
            ()
        };
        1
    }
}
fn main[a: Alloc[heap], th: Threads]() -> Int { with c = Threaded[th, a] { c.run() } }
