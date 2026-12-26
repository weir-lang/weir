// corpus.md §5.K.207 R-residual-inner-handler-of-the-same-name ❌ R-Residual: a `within` block performs on a capability from outside it and on one it installs, both of handler `H`; only the second is its own
// Found by selfhost/fuzz (7245430): the self-hosted check told the two apart by their handler.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
effect Y { linear op y() -> Int; }
handler H for Y { linear y() cont k { resume k(2) } }
fn main() -> Int { with h = H { within names only {} edges {} { h.y(); with h = H { h.y() } } } }
