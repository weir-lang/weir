// corpus.md §5.V R-atomic-ord-fence-relaxed ❌ R-AtomicOrd
// `fence` and `compiler_fence` admit `Acquire`, `Release`, `AcqRel` and `SeqCst`; a `Relaxed` fence would order nothing (systems.md §4.2, decision 3898). The other eight fences are accepted.
//~ ERROR R-AtomicOrd @15
//~ ERROR R-AtomicOrd @16
//~ UNCHECKED ill-formed
fn main() -> Int {
    fence(Acquire);
    fence(Release);
    fence(AcqRel);
    fence(SeqCst);
    compiler_fence(Acquire);
    compiler_fence(Release);
    compiler_fence(AcqRel);
    compiler_fence(SeqCst);
    fence(Relaxed);
    compiler_fence(Relaxed);
    0
}
