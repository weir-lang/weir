// corpus.md §5.K.3 A-tracked-destroy-caps-scope ✅ R-DropRow clause 9: releasing `r` with `destroy[db]` gives a stored `File`'s glue the `Fs` in scope, since `db` holds none
// Was R-DropRow while explicit capabilities replaced lexical lookup; `caps` now come first and scope after (decision 2160).
//~ OUTCOME value ()
//~ TRACE close
// --- shared setup ---
effect Fs { tail op close(fd: Int) -> Unit; }
handler FsLog for Fs { tail close(fd: Int) { event("close") } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
// --- case ---
effect Db { tail op log(m: Str) -> Unit; }
handler DbLog for Db { tail log(m: Str) { event(m) } }
fn main[al: Alloc]() -> Unit {
    with fs = FsLog { with db = DbLog { let r = tracked_arena[al](); let f = alloc_ref(r, File { fd: 1 }); destroy[db] r } }
}
//| with fs = FsLog { with db = DbLog { …; destroy[db] r } }
