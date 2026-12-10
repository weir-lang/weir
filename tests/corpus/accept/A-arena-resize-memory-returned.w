// corpus.md §5.K.51 A-arena-resize-memory-returned ✅ R-Owner: a raw allocation an arena shrinks and grows in place counts its new slots against the memory limit, and its arena's release returns that count, so twenty rounds of a 1 MiB allocation stay under the limit, and the count stays above what is freed after it
// Each round counts 16 MiB of slots for `x`, 128 bytes after the shrink, 16 MiB again after the growth, and nothing after the release; a count kept wrong by a resize would pass 256 MiB within twenty rounds, or fall below zero when `held`, counted before the resizes, ends after them. (kills `resized`'s count arithmetic)
//~ OUTCOME value 20
fn main[al: Alloc]() -> Int {
    let i = 0;
    let n = 0;
    loop {
        if i == 20 { break } else { () };
        let held: Bytes[4096] = bytes_new(4096);
        let s = arena[al]();
        with s {
            let x = alloc_raw<u8>[s.alloc](1048576usize);
            let a = unsafe { resize_raw[s.alloc](x, 1048576usize, 8usize) };
            let b = unsafe { resize_raw[s.alloc](x, 8usize, 1048576usize) };
            if a { if b { n = n +% 1 } else { () } } else { () }
        };
        destroy s;
        i = i +% 1
    };
    n
}
