// corpus.md §5.K.14 A-drop-ghost-generic-sigs ✅ The ghost check of a drop body uses declared kinds; it creates no instances, so `helper` and `Inner`'s glue are checked only with the `tail` handler actually supplied

// (kills `src/check/driver.rs:571:22: replace > with < in Checker<'p>::callee_summary`; `src/check/driver.rs:607:22: replace > with < in Checker<'p>::drop_instance`; decision 151 removed the code both mutate)
//~ OUTCOME value ()
//~ TRACE close, close
struct Tok: linear {}
effect Fs { fallible op close(fd: Int) -> Unit; }
handler FsQuiet for Fs { tail close(fd: Int) { event("close") } }
fn helper[fs: Fs]() -> Unit { let t = Tok {}; fs.close(1); discard t }
struct Inner: destruct { fd: Int } drop[fs: Fs] { let t = Tok {}; fs.close(self.fd); discard t }
struct File: destruct { fd: Int } drop[fs: Fs] { helper[fs](); let i = Inner { fd: self.fd }; destroy i }
fn main() -> Unit { with fs = FsQuiet { let f = File { fd: 1 }; destroy f } }
//| struct Tok: linear {}
//| effect Fs { fallible op close(fd: Int) -> Unit; }
//| handler FsQuiet for Fs { tail close(fd: Int) { event("close") } }
//| fn helper[fs: Fs]() -> Unit { let t = Tok {}; fs.close(1); discard t }
//| struct Inner: destruct { fd: Int } drop[fs: Fs] { let t = Tok {}; fs.close(self.fd); discard t }
//| struct File: destruct { fd: Int } drop[fs: Fs] { helper[fs](); let i = Inner { fd: self.fd }; destroy i }
//| fn main() -> Unit { with fs = FsQuiet { let f = File { fd: 1 }; destroy f } }
