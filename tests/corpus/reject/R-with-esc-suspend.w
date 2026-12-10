// corpus.md §5.K.4 R-with-esc-suspend ❌ R-Conform The inner handler's clause suspends through `fl`; ω_esc propagates past its `with` into the tail clause (R-With, R-Conform)

// --- shared setup ---
effect Flush { linear op flush() -> Unit; }
handler Flusher for Flush { linear flush() cont k { resume k(()) } }
// --- case ---

//~ ERROR R-Conform @12
effect Wait { linear op wait() -> Unit; }
handler Waiter[fl: Flush] for Wait shared { linear wait() cont k { fl.flush(); resume k(()) } }
effect Lookup { tail op find() -> Int; }
handler Slow[fl: Flush] for Lookup shared { tail find() { with w = Waiter[fl] { w.wait(); 1 } } }
fn main() -> Int { with fl = Flusher { with l = Slow[fl] { l.find() } } }
//| effect Wait { linear op wait() -> Unit; }
//| handler Waiter[fl: Flush]: shared for Wait { linear wait() cont k { fl.flush(); resume k(()) } }
//| effect Lookup { tail op find() -> Int; }
//| handler Slow[fl: Flush]: shared for Lookup { tail find() { with w = Waiter[fl] { w.wait(); 1 } } }
//| fn main() -> Int { with fl = Flusher { with l = Slow[fl] { l.find() } } }
