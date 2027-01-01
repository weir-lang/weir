//! The standard library (surface.md §11, decision 825): the package `std/` at the repository
//! root, embedded in the binary. A `use` path whose first segment is `std` resolves against
//! this copy, never the file system, so the CLI, the LSP, the playground and the tests read
//! one std with no search path. Its files are placed under the virtual root `ROOT`, which no
//! loader reaches: `package::Std` answers for it. This module is the data alone: the embedded
//! files, their names, and their read-only copy on disk (`on_disk`, through `crate::cache`).

use std::path::{Path, PathBuf};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// The directory the embedded std's files are named under, as diagnostics show them.
pub const ROOT: &str = "<std>";

/// The package's name, the reserved first segment of a `use` path.
pub const NAME: &str = "std";

/// Every file of `std/`, by its path from the package root: its manifest, each module and
/// each committed `.iface`. `tests/std.rs` checks that it lists exactly the files of `std/`.
pub const FILES: &[(&str, &str)] = &[
    ("weir.pkg", include_str!("../std/weir.pkg")),
    ("alloc.weir", include_str!("../std/alloc.weir")),
    ("alloc.iface", include_str!("../std/alloc.iface")),
    ("args.weir", include_str!("../std/args.weir")),
    ("args.iface", include_str!("../std/args.iface")),
    ("base64.weir", include_str!("../std/base64.weir")),
    ("base64.iface", include_str!("../std/base64.iface")),
    ("btree.weir", include_str!("../std/btree.weir")),
    ("btree.iface", include_str!("../std/btree.iface")),
    ("buf.weir", include_str!("../std/buf.weir")),
    ("buf.iface", include_str!("../std/buf.iface")),
    ("bytes.weir", include_str!("../std/bytes.weir")),
    ("bytes.iface", include_str!("../std/bytes.iface")),
    ("calendar.weir", include_str!("../std/calendar.weir")),
    ("calendar.iface", include_str!("../std/calendar.iface")),
    ("cell.weir", include_str!("../std/cell.weir")),
    ("cell.iface", include_str!("../std/cell.iface")),
    ("char.weir", include_str!("../std/char.weir")),
    ("char.iface", include_str!("../std/char.iface")),
    ("cli.weir", include_str!("../std/cli.weir")),
    ("cli.iface", include_str!("../std/cli.iface")),
    ("clone.weir", include_str!("../std/clone.weir")),
    ("clone.iface", include_str!("../std/clone.iface")),
    ("cmp.weir", include_str!("../std/cmp.weir")),
    ("cmp.iface", include_str!("../std/cmp.iface")),
    ("codec.weir", include_str!("../std/codec.weir")),
    ("codec.iface", include_str!("../std/codec.iface")),
    ("command.weir", include_str!("../std/command.weir")),
    ("command.iface", include_str!("../std/command.iface")),
    ("compress.weir", include_str!("../std/compress.weir")),
    ("compress.iface", include_str!("../std/compress.iface")),
    ("cstr.weir", include_str!("../std/cstr.weir")),
    ("cstr.iface", include_str!("../std/cstr.iface")),
    ("csv.weir", include_str!("../std/csv.weir")),
    ("csv.iface", include_str!("../std/csv.iface")),
    ("debug.weir", include_str!("../std/debug.weir")),
    ("debug.iface", include_str!("../std/debug.iface")),
    ("default.weir", include_str!("../std/default.weir")),
    ("default.iface", include_str!("../std/default.iface")),
    ("deque.weir", include_str!("../std/deque.weir")),
    ("deque.iface", include_str!("../std/deque.iface")),
    ("device.iface", include_str!("../std/device.iface")),
    ("device.weir", include_str!("../std/device.weir")),
    ("durable.weir", include_str!("../std/durable.weir")),
    ("durable.iface", include_str!("../std/durable.iface")),
    ("effect.weir", include_str!("../std/effect.weir")),
    ("effect.iface", include_str!("../std/effect.iface")),
    ("env.weir", include_str!("../std/env.weir")),
    ("env.iface", include_str!("../std/env.iface")),
    ("error.weir", include_str!("../std/error.weir")),
    ("error.iface", include_str!("../std/error.iface")),
    ("filelock.weir", include_str!("../std/filelock.weir")),
    ("filelock.iface", include_str!("../std/filelock.iface")),
    ("fs.weir", include_str!("../std/fs.weir")),
    ("fs.iface", include_str!("../std/fs.iface")),
    ("fun.weir", include_str!("../std/fun.weir")),
    ("fun.iface", include_str!("../std/fun.iface")),
    ("glob.weir", include_str!("../std/glob.weir")),
    ("glob.iface", include_str!("../std/glob.iface")),
    ("graph.weir", include_str!("../std/graph.weir")),
    ("graph.iface", include_str!("../std/graph.iface")),
    ("grapheme.weir", include_str!("../std/grapheme.weir")),
    ("grapheme.iface", include_str!("../std/grapheme.iface")),
    ("hash.weir", include_str!("../std/hash.weir")),
    ("hash.iface", include_str!("../std/hash.iface")),
    ("heap.weir", include_str!("../std/heap.weir")),
    ("heap.iface", include_str!("../std/heap.iface")),
    ("hex.weir", include_str!("../std/hex.weir")),
    ("hex.iface", include_str!("../std/hex.iface")),
    ("id.weir", include_str!("../std/id.weir")),
    ("id.iface", include_str!("../std/id.iface")),
    ("io.weir", include_str!("../std/io.weir")),
    ("io.iface", include_str!("../std/io.iface")),
    ("ip.weir", include_str!("../std/ip.weir")),
    ("ip.iface", include_str!("../std/ip.iface")),
    ("iter.weir", include_str!("../std/iter.weir")),
    ("iter.iface", include_str!("../std/iter.iface")),
    ("json.weir", include_str!("../std/json.weir")),
    ("json.iface", include_str!("../std/json.iface")),
    ("lend.weir", include_str!("../std/lend.weir")),
    ("lend.iface", include_str!("../std/lend.iface")),
    ("lockfree.weir", include_str!("../std/lockfree.weir")),
    ("lockfree.iface", include_str!("../std/lockfree.iface")),
    ("log.weir", include_str!("../std/log.weir")),
    ("log.iface", include_str!("../std/log.iface")),
    ("map.weir", include_str!("../std/map.weir")),
    ("map.iface", include_str!("../std/map.iface")),
    ("math.weir", include_str!("../std/math.weir")),
    ("math.iface", include_str!("../std/math.iface")),
    ("memfs.weir", include_str!("../std/memfs.weir")),
    ("memfs.iface", include_str!("../std/memfs.iface")),
    ("net.weir", include_str!("../std/net.weir")),
    ("net.iface", include_str!("../std/net.iface")),
    ("num.weir", include_str!("../std/num.weir")),
    ("num.iface", include_str!("../std/num.iface")),
    ("option.weir", include_str!("../std/option.weir")),
    ("option.iface", include_str!("../std/option.iface")),
    ("panic.weir", include_str!("../std/panic.weir")),
    ("panic.iface", include_str!("../std/panic.iface")),
    ("parallel.weir", include_str!("../std/parallel.weir")),
    ("parallel.iface", include_str!("../std/parallel.iface")),
    ("path.weir", include_str!("../std/path.weir")),
    ("path.iface", include_str!("../std/path.iface")),
    ("percent.weir", include_str!("../std/percent.weir")),
    ("percent.iface", include_str!("../std/percent.iface")),
    ("prelude.weir", include_str!("../std/prelude.weir")),
    ("process.weir", include_str!("../std/process.weir")),
    ("process.iface", include_str!("../std/process.iface")),
    ("program.weir", include_str!("../std/program.weir")),
    ("program.iface", include_str!("../std/program.iface")),
    ("prop.weir", include_str!("../std/prop.weir")),
    ("prop.iface", include_str!("../std/prop.iface")),
    ("rand.weir", include_str!("../std/rand.weir")),
    ("rand.iface", include_str!("../std/rand.iface")),
    ("raw.weir", include_str!("../std/raw.weir")),
    ("regex.weir", include_str!("../std/regex.weir")),
    ("regex.iface", include_str!("../std/regex.iface")),
    ("result.weir", include_str!("../std/result.weir")),
    ("result.iface", include_str!("../std/result.iface")),
    ("retire.weir", include_str!("../std/retire.weir")),
    ("retire.iface", include_str!("../std/retire.iface")),
    ("scan.weir", include_str!("../std/scan.weir")),
    ("scan.iface", include_str!("../std/scan.iface")),
    ("sched.weir", include_str!("../std/sched.weir")),
    ("set.weir", include_str!("../std/set.weir")),
    ("set.iface", include_str!("../std/set.iface")),
    ("signal.weir", include_str!("../std/signal.weir")),
    ("signal.iface", include_str!("../std/signal.iface")),
    ("sim.weir", include_str!("../std/sim.weir")),
    ("sim.iface", include_str!("../std/sim.iface")),
    ("simd.weir", include_str!("../std/simd.weir")),
    ("slice.weir", include_str!("../std/slice.weir")),
    ("slice.iface", include_str!("../std/slice.iface")),
    ("str.weir", include_str!("../std/str.weir")),
    ("str.iface", include_str!("../std/str.iface")),
    ("string.weir", include_str!("../std/string.weir")),
    ("string.iface", include_str!("../std/string.iface")),
    ("sync.weir", include_str!("../std/sync.weir")),
    ("sync.iface", include_str!("../std/sync.iface")),
    ("task.weir", include_str!("../std/task.weir")),
    ("task.iface", include_str!("../std/task.iface")),
    ("tempdir.weir", include_str!("../std/tempdir.weir")),
    ("tempdir.iface", include_str!("../std/tempdir.iface")),
    ("term.weir", include_str!("../std/term.weir")),
    ("term.iface", include_str!("../std/term.iface")),
    ("test.weir", include_str!("../std/test.weir")),
    ("test.iface", include_str!("../std/test.iface")),
    ("text.weir", include_str!("../std/text.weir")),
    ("text.iface", include_str!("../std/text.iface")),
    ("thread.weir", include_str!("../std/thread.weir")),
    ("thread.iface", include_str!("../std/thread.iface")),
    ("time.weir", include_str!("../std/time.weir")),
    ("time.iface", include_str!("../std/time.iface")),
    ("toml.weir", include_str!("../std/toml.weir")),
    ("toml.iface", include_str!("../std/toml.iface")),
    ("tuple.weir", include_str!("../std/tuple.weir")),
    ("tuple.iface", include_str!("../std/tuple.iface")),
    ("ucd.weir", include_str!("../std/ucd.weir")),
    ("ucd.iface", include_str!("../std/ucd.iface")),
    ("unicode.weir", include_str!("../std/unicode.weir")),
    ("unicode.iface", include_str!("../std/unicode.iface")),
    ("utf16.weir", include_str!("../std/utf16.weir")),
    ("utf16.iface", include_str!("../std/utf16.iface")),
    ("utf8.weir", include_str!("../std/utf8.weir")),
    ("utf8.iface", include_str!("../std/utf8.iface")),
    ("width.weir", include_str!("../std/width.weir")),
    ("width.iface", include_str!("../std/width.iface")),
    ("wire.weir", include_str!("../std/wire.weir")),
    ("wire.iface", include_str!("../std/wire.iface")),
    ("zone.weir", include_str!("../std/zone.weir")),
    ("zone.iface", include_str!("../std/zone.iface")),
];

/// The path of `path` from `ROOT`, when it is under it.
fn under_root(path: &Path) -> Option<&Path> {
    path.strip_prefix(ROOT).ok()
}

/// Whether `path` names a file of the embedded std.
pub fn is_std(path: &Path) -> bool {
    under_root(path).is_some()
}

/// The embedded text of the std file at `path` (under `ROOT`).
pub fn file(path: &Path) -> Option<&'static str> {
    Embedded::at(path).map(Embedded::text)
}

/// A file of the embedded std, by its place in `FILES`: what the per-process tables of its
/// text are indexed by.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Embedded(u16);

impl Embedded {
    /// The embedded file at `path` (under `ROOT`).
    pub fn at(path: &Path) -> Option<Embedded> {
        let rel = under_root(path)?.to_str()?;
        let i = FILES.iter().position(|(name, _)| *name == rel)?;
        Some(Embedded(i as u16))
    }

    /// `at`, when `text` is the file's embedded text: a loader may serve another at its path.
    pub fn of(path: &Path, text: &str) -> Option<Embedded> {
        Embedded::at(path).filter(|e| e.text() == text)
    }

    /// Each module of std, with its name (`heap` of `std::heap`).
    pub fn modules() -> impl Iterator<Item = (&'static str, Embedded)> {
        (FILES.iter().enumerate())
            .filter_map(|(i, (file, _))| Some((file.strip_suffix(".weir")?, Embedded(i as u16))))
    }

    /// Its place in `FILES`.
    pub fn index(self) -> usize {
        usize::from(self.0)
    }

    pub fn text(self) -> &'static str {
        FILES[self.index()].1
    }

    /// The id a program loading it, its embedded text, gives it (`FileId::EMBEDDED`).
    pub fn file_id(self) -> crate::syntax::FileId {
        crate::syntax::FileId::User(crate::syntax::FileId::EMBEDDED + u32::from(self.0))
    }
}

/// The std module whose source declares a `pub` item named `name` at its top level (`buf` for
/// `Buf`), the first in file order: what a name no scope resolves would be imported from (an
/// `S-Name`'s `use std::buf::{Buf};`).
pub fn module_of(name: &str) -> Option<&'static str> {
    lookup(STD_ITEMS, name)
}

/// `module_of` for a `pub trait` only: the std module declaring a trait named `name`, whichever
/// modules a program loaded.
pub fn trait_module_of(name: &str) -> Option<&'static str> {
    lookup(STD_TRAITS, name)
}

/// The std module whose `#[builtin] pub fn` declares the built-in `name` (surface.md §3
/// "Built-in declarations"): its home, which a call outside it reaches through a `use`, but for
/// `prelude`'s, which every module calls by name.
pub fn builtin_home(name: &str) -> Option<&'static str> {
    lookup(STD_BUILTINS, name)
}

/// The home of the built-ins every module calls without a `use`.
pub const PRELUDE: &str = "prelude";

/// The module `table`, sorted by item name, gives `name`.
fn lookup(table: &'static [(&str, &str)], name: &str) -> Option<&'static str> {
    let at = table.binary_search_by_key(&name, |&(item, _)| item).ok()?;
    Some(table[at].1)
}

/// `module_of`'s index: each top-level `pub` item of std's modules with the first module in
/// file order declaring it, sorted by item name. Generated by build.rs (`scan::index`) from
/// std's text, which is constant per binary.
static STD_ITEMS: &[(&str, &str)] = &include!(concat!(env!("OUT_DIR"), "/std_items.rs"));

/// `trait_module_of`'s index: `STD_ITEMS` over the `pub trait`s alone.
static STD_TRAITS: &[(&str, &str)] = &include!(concat!(env!("OUT_DIR"), "/std_traits.rs"));

/// `builtin_home`'s index: the `#[builtin] pub fn`s of `STD_ITEMS`.
static STD_BUILTINS: &[(&str, &str)] = &include!(concat!(env!("OUT_DIR"), "/std_builtins.rs"));

#[cfg(test)]
mod scan;

/// How long `on_disk` answers a failed copy's error before trying again.
const COPY_RETRY: Duration = Duration::from_secs(30);

/// The directory holding a read-only copy of every file of the embedded std, written once per
/// std in the per-user cache (`cache::cached_std`; decision 1530): the files an editor opens
/// where the LSP names a place in std. `Err` says why the copy could not be made; a failure is
/// tried again `COPY_RETRY` later, so a full disk or a cache made unwritable for a while does not
/// leave a long-lived server without std's files.
#[expect(clippy::disallowed_methods, reason = "the LSP's, never the engine's")]
pub fn on_disk() -> Result<&'static Path, String> {
    static DIR: OnceLock<PathBuf> = OnceLock::new();
    static FAILED: Mutex<Option<(Instant, String)>> = Mutex::new(None);
    // A cache may be emptied, or evict the copy, under a server that runs for days.
    let copied = || DIR.get().filter(|dir| dir.is_dir());
    if let Some(dir) = copied() {
        return Ok(dir);
    }
    let mut failed = FAILED.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(dir) = copied() {
        return Ok(dir);
    }
    if let Some((at, why)) = &*failed
        && at.elapsed() < COPY_RETRY
    {
        return Err(why.clone());
    }
    match crate::cache::cached_std(FILES) {
        Ok(dir) => {
            *failed = None;
            Ok(DIR.get_or_init(|| dir))
        }
        Err(crate::cache::Error(why)) => {
            *failed = Some((Instant::now(), why.clone()));
            Err(why)
        }
    }
}

/// The copy on disk (`on_disk`) of the std file at `path` (under `ROOT`).
pub fn disk_path(path: &Path) -> Result<PathBuf, String> {
    let rel = under_root(path).ok_or("not a std file")?;
    Ok(on_disk()?.join(rel))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The generated table is `scan::index` over the embedded modules in `FILES`'s order: build.rs
    /// read every module of `std/`, in that order.
    #[test]
    fn module_of_is_the_scan_of_the_embedded_modules() {
        let modules =
            (FILES.iter()).filter_map(|(f, text)| Some((f.strip_suffix(".weir")?, *text)));
        assert_eq!(STD_ITEMS, scan::index(modules.clone(), scan::Items::Any));
        assert_eq!(
            STD_TRAITS,
            scan::index(modules.clone(), scan::Items::Traits)
        );
        assert_eq!(STD_BUILTINS, scan::index(modules, scan::Items::Builtins));
        assert_eq!(module_of("Buf"), Some("buf"));
        assert_eq!(module_of("buf"), None);
        assert_eq!(trait_module_of("Debug"), Some("debug"));
        assert_eq!(trait_module_of("Buf"), None);
    }
}
