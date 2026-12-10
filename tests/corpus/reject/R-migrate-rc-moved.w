// corpus.md §5.L.2 R-migrate-rc-moved ❌ R-Migrate

// `r` is only moved after the suspension, never read through; moving non-portable state on another thread is a use (migration monitor).
//~ ERROR R-Migrate @6
//~ UNCHECKED violation migration
fn main[alloc: Alloc, fr: Free]() -> Int { with io = WorkStealing { let r = rc[alloc](1); io.readable() on_abort { destroy r }; let s = r; destroy s; 1 } }
//| with io = WorkStealing { let r = rc[alloc](1); io.readable() on_abort { destroy r }; let s = r; destroy s; 1 }
