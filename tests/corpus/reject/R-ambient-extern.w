// corpus.md §5.G R-ambient-extern ❌ R-Residual

// No declared row: the extern's row is ⊤.
//~ ERROR R-Residual @7
//~ UNCHECKED violation effect-row
extern "C" fn mystery() -> Unit { () }
fn cb() -> Unit within realtime { mystery() }
fn main() -> Unit { cb() }
//| extern "C" fn mystery();
//| fn cb() within realtime { unsafe { mystery() } }
