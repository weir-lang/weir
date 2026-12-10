// corpus.md §5.K.4 R-with-body-suspend ❌ R-Conform The body's S edge through outer `fl` survives the inner `with` (ω_body' removes only edges to that handler)

// --- shared setup ---
effect Flush { linear op flush() -> Unit; }
handler Flusher for Flush { linear flush() cont k { resume k(()) } }
// --- case ---

//~ ERROR R-Conform @12
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
effect Lookup { tail op find() -> Int; }
handler Slow[fl: Flush] for Lookup shared { tail find() { with d = DbLog { fl.flush(); 1 } } }
fn main() -> Int { with fl = Flusher { with l = Slow[fl] { l.find() } } }
//| effect Db { tail op log(m: Str) -> Unit; }
//| handler DbLog for Db { tail log(m: Str) { event(m) } }
//| effect Lookup { tail op find() -> Int; }
//| handler Slow[fl: Flush]: shared for Lookup { tail find() { with d = DbLog { fl.flush(); 1 } } }
//| fn main() -> Int { with fl = Flusher { with l = Slow[fl] { l.find() } } }
