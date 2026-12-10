// corpus.md §5.V R-generic-drops-raise ❌ R-Bound, R-TypeBound
// `destroy[f] x` with `T: drops {f}` checks that `f`'s bound has no A edge at the generic site, and `check_targ_drops` checks `glue_instance` on the type argument's destructor against the capabilities in `drops` even when the body forgets `x`, so supplying a `fallible` or exclusive capability where the destructor needs `tail` or `shared` is R-Bound (cleanup-escape monitor when the destructor unwinds).
//~ ERROR R-Bound @24
//~ ERROR R-Bound @28
//~ ERROR R-TypeBound @28
//~ ERROR R-Bound @31
//~ ERROR R-TypeBound @31
//~ ERROR R-TypeBound @36
//~ UNCHECKED violation cleanup-escape
effect Fs { fallible op close(fd: Int) -> Unit; }
effect Lg { tail op log(m: Str) -> Unit; }
handler FailFs for Fs { fallible close(fd: Int) { abort(()) } }
handler HFs for Fs { tail close(fd: Int) { event("close") } }
handler SharedFs for Fs shared { tail close(fd: Int) { event("close") } }
handler HLg for Lg { tail log(m: Str) { event(m) } }
handler SharedLg for Lg shared { tail log(m: Str) { event(m) } }
struct File: destruct { fd: Int } drop[fs: Fs] { fs.close(self.fd) }
struct SharedFile: destruct { fd: Int } drop[fs: Fs, lg: Lg shared] { fs.close(self.fd); lg.log("x") }
struct TwoShared: destruct { fd: Int } drop[fs: Fs shared, lg: Lg shared] { fs.close(self.fd); lg.log("x") }
fn kill<T: drops {f}>[f: Fs](x: T) -> Unit { destroy[f] x }
fn leak_targ<T: forget drops {f, l}>[f: Fs {close: tail}, l: Lg](x: T) -> Unit { forget x }
fn main() -> Unit {
    with fs = FailFs {
        kill<File>[fs](File { fd: 1 })
    };
    with fs = HFs {
        with lg = SharedLg {
            leak_targ<Option<TwoShared>>[fs, lg](None<TwoShared>)
        };
        with lg = HLg {
            leak_targ<Option<SharedFile>>[fs, lg](None<SharedFile>)
        }
    };
    with sfs = HFs {
        with slg = SharedLg {
            leak_targ<Option<SharedFile>>[sfs, slg](None<SharedFile>)
        }
    }
}
