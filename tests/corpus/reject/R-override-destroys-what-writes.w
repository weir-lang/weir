// corpus.md §5.W.17 R-override-destroys-what-writes ❌ R-Override: a function that runs for another destroys what the other hands back, whose glue writes the storage of a region

// `Same__kept` answers the value it is given and destroys none, so neither its interface nor its caller has what the glue of one does. At `D` its glue writes the storage of the region `D` names (clause 5).
// --- shared setup ---
effect Same<Self_> { tail op same(__self: &Self_, o: &Self_) -> Bool row {}; }
struct V: forget copy { len: u32, cap: u32 }
struct D: destruct { h: Ref[home] V } drop { self.h.len = 4294967295u32; }
// --- case ---
//~ ERROR R-Override @12
handler Same__D<p: region> for Same<D[p]> shared { tail same(__self: &D[p], o: &D[p]) { true } }
fn Same__kept<Self_>[Same: Same<Self_> row {diverge}](s: Self_) -> Option<Self_> { Some<Self_>(s) }
fn Same__D__kept<p: region>[Same: Same<D[p]> row {diverge}](s: D[p]) -> Option<D[p]> { destroy s; None<D[p]> }
canon Same<D[_]> = Same__D { Same__kept = Same__D__kept };
fn main() -> Int { 0 }
