// corpus.md §5.K.51 A-arena-chunk-sizes ✅ R-Owner: an arena takes chunks from its backing by rt.c's policy: at least 4096 bytes, double its newest chunk, the request rounded up to a power of two up to 1 MiB, the request itself past it; a bump that fits its newest chunk takes none (trace `alloc, 4k, alloc, 8k, alloc, 16k, alloc, 64k, alloc, big, free, free, free, free, free`)
// Requests of 4080, 5000, 3000, 4000, 40000 and 1120000 bytes, each with the chunk's 16-byte header: 4096 bytes is a power of two and takes no larger chunk; 5016 after a 4096-byte chunk takes 8192; 3000 fits the 3176 bytes left; 4016 takes 16384 after 8192; 40016 after 16384 is rounded up from 32768 to 65536; 1120016 passes the 1 MiB class and is taken as is. The arena's release gives the five chunks back. (kills `chunk_size`'s class arithmetic and loop guards, and `owner_alloc`'s room `end - cur`)
//~ OUTCOME value 1
//~ TRACE alloc, 4k, alloc, 8k, alloc, 16k, alloc, 64k, alloc, big, free, free, free, free, free
fn say(n: usize) -> Unit { if n == 4096usize { event("4k") } else { if n == 8192usize { event("8k") } else { if n == 16384usize { event("16k") } else { if n == 65536usize { event("64k") } else { if n == 1120016usize { event("big") } else { event("other") } } } } } }
handler Trace[up: Alloc] for Alloc region up { tail alloc(l: Layout) { event("alloc"); say(l.size); up.alloc(l) } tail free(p: Mem[_]) { event("free"); up.free(p) } tail resize(p: &mut Mem[_], l: Layout) { up.resize(p, l) } }
fn main[al: Alloc]() -> Int {
    with t = Trace[al] {
        let s = arena[t]();
        with s {
            let a = alloc_raw<u8>[s.alloc](4080usize);
            let b = alloc_raw<u8>[s.alloc](5000usize);
            let c = alloc_raw<u8>[s.alloc](3000usize);
            let d = alloc_raw<u8>[s.alloc](4000usize);
            let e = alloc_raw<u8>[s.alloc](40000usize);
            let f = alloc_raw<Int>[s.alloc](140000usize);
            ()
        };
        destroy s;
        1
    }
}
