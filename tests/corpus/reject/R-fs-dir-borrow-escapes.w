// corpus.md §5.R.8 R-fs-dir-borrow-escapes ❌ R-Escape: a function returns `&d` of the directory descriptor it was given and closed, so the borrow would outlive the capability it names
// A directory is a `linear` `Fd`: the borrow rules that keep any `&Fd` from outliving its descriptor keep a directory capability inside its scope, with no rule of its own (decision 4130). Static only.
//~ ERROR R-Escape @7
fn dir_of[sy: Sys](d: Fd) -> &Fd {
    let r = &d;
    sys_run[sy](op_close(d));
    r
}
fn main() -> Int { 0 }

//| // surface R-fs-dir-borrow-escapes
//| //~ ERROR R-Escape @7
//| // `dir_of` returns `&d` of the directory descriptor it was given and closed.
//| fn dir_of(d: Fd) -> &Fd with Sys {
//|     let r = &d;
//|     sys_run(op_close(d));
//|     r
//| }
//|
//| fn main() -> Int {
//|     0
//| }
