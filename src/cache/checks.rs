//! The kept check (docs/state-machines.md F-Checks): what a run reads of an accepted check,
//! kept in the per-user cache under a key of the running binary and every input of the
//! program's load, so a later run of the same program by the same binary skips the check, which
//! is a function of the program alone (core.md §3.7). Every failure to read or write an entry
//! is a miss, never an error.

use std::cell::RefCell;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

use super::{Scratch, cache_dir};
use crate::check::Literals;
use crate::sha256::Sha256;
use crate::surface::{LoadOptions, Loader, PackageRoot};
use crate::syntax::{ExprId, IntTy, ItemId, Ty};

/// The entry layout's version: bumped when it, or what of `Literals` a run reads, changes.
const FORMAT: u32 = 1;
const MAGIC: &[u8] = b"weir-check\n";
/// What every entry's file name starts with, before its key.
pub(super) const PREFIX: &str = "check-";
/// The scratch directories an entry is written in before its rename.
pub(super) const SCRATCH: &str = "chk";
/// Entries kept at most: a write past it removes the least recently used.
const MAX_ENTRIES: usize = 1024;
/// `0` turns the cache off (docs/commands.md).
const SWITCH: &str = "WEIR_CHECK_CACHE";
/// Where a mutation schema build records the mutants a run reaches: the checker's code must run
/// under it, so nothing is read or kept.
const REACH: &str = "WEIR_SCHEMA_REACH";
/// The variables in the key: where fetched dependencies live (`package::lock::home`), and the
/// mutant a schema build runs, so each mutant keeps checks of its own.
const KEY_VARS: [&str; 4] = ["WEIR_HOME", "XDG_CACHE_HOME", "HOME", "WEIR_SCHEMA_MUTANT"];

/// A program's key (the binary, the cache's format, the key's variables, the load's options and
/// every text the load read, by name) and the cache directory its entry is in, made by `owner`.
#[derive(Debug)]
pub struct Key {
    hash: String,
    dir: PathBuf,
    owner: u32,
}

/// `inner`, recording every answer it gives into the key of the program loaded through it.
pub struct Recorder<'a> {
    inner: &'a dyn Loader,
    read: RefCell<Sha256>,
}

impl<'a> Recorder<'a> {
    pub fn new(inner: &'a dyn Loader) -> Recorder<'a> {
        Recorder {
            inner,
            read: RefCell::default(),
        }
    }

    /// The key of the program at `path` with text `src` loaded with `opts` through this
    /// recorder, in the per-user cache; `None` when the cache is off or the running weir cannot
    /// be told apart from another (`binary`).
    pub fn key(self, path: &str, src: &str, opts: LoadOptions) -> Option<Key> {
        if !on() {
            return None;
        }
        self.key_in(cache_dir(Some(owner()?)).ok()?, path, src, opts)
    }

    /// `key`, its entry in `dir`, whatever the switches say (the tests' entry).
    pub fn key_in(self, dir: PathBuf, path: &str, src: &str, opts: LoadOptions) -> Option<Key> {
        let vars = KEY_VARS.map(std::env::var_os);
        let hash = self.digest(&binary()?, &vars, path, src, opts);
        Some(Key {
            hash,
            dir,
            owner: owner()?,
        })
    }

    /// The key's hash for the binary whose build id is `binary` under `vars` (`KEY_VARS`' values).
    fn digest(
        self,
        binary: &[u8],
        vars: &[Option<OsString>],
        path: &str,
        src: &str,
        opts: LoadOptions,
    ) -> String {
        let mut h = Sha256::default();
        field(&mut h, &FORMAT.to_le_bytes());
        field(&mut h, binary);
        for v in vars {
            maybe(&mut h, v.as_ref().map(|s| s.as_encoded_bytes()));
        }
        field(&mut h, format!("{opts:?}").as_bytes());
        field(&mut h, path.as_bytes());
        field(&mut h, src.as_bytes());
        field(&mut h, self.read.into_inner().hex().as_bytes());
        h.hex()
    }
}

/// Whether the cache is on: neither switched off nor under a schema build's recording.
fn on() -> bool {
    std::env::var_os(SWITCH).is_none_or(|v| v != "0") && std::env::var_os(REACH).is_none()
}

impl Loader for Recorder<'_> {
    fn load(&self, path: &Path) -> Option<String> {
        let text = self.inner.load(path);
        let h = &mut *self.read.borrow_mut();
        field(h, b"load");
        field(h, path.as_os_str().as_encoded_bytes());
        maybe(h, text.as_deref().map(str::as_bytes));
        text
    }

    fn package(&self, dir: &Path) -> Option<PackageRoot> {
        let root = self.inner.package(dir);
        let h = &mut *self.read.borrow_mut();
        field(h, b"package");
        field(h, dir.as_os_str().as_encoded_bytes());
        field(h, format!("{root:?}").as_bytes());
        root
    }

    fn doc_test(&self, path: &Path) -> bool {
        let doc = self.inner.doc_test(path);
        let h = &mut *self.read.borrow_mut();
        field(h, b"doc_test");
        field(h, path.as_os_str().as_encoded_bytes());
        field(h, &[u8::from(doc)]);
        doc
    }
}

/// `bytes` into `h`, after their length, so no two sequences of fields hash alike.
fn field(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

/// `bytes` into `h` as `field` does, told apart from none.
fn maybe(h: &mut Sha256, bytes: Option<&[u8]>) {
    match bytes {
        Some(b) => {
            h.update(&[1]);
            field(h, b);
        }
        None => h.update(&[0]),
    }
}

/// The running weir's GNU build id (`build_id`) from `/proc/self/exe`, which names the running
/// program only when the kernel loaded it as an executable with an interpreter: started as
/// `ld.so ./weir`, it names the loader, which has no `PT_INTERP`, and a static weir has none
/// either, so neither keeps anything.
#[cfg(target_os = "linux")]
fn binary() -> Option<Vec<u8>> {
    build_id(&fs::File::open("/proc/self/exe").ok()?)
}

#[cfg(not(target_os = "linux"))]
fn binary() -> Option<Vec<u8>> {
    None
}

/// The GNU build id of ELF executable `f` (64-bit, little-endian; the linker's hash of its
/// contents, which tells two builds apart however they were copied), when it has one and
/// names an interpreter (`PT_INTERP`).
#[cfg(unix)]
fn build_id(f: &fs::File) -> Option<Vec<u8>> {
    use std::os::unix::fs::FileExt;
    /// Past this, a program header table or note segment is no linker's.
    const LIMIT: u64 = 1 << 20;
    const PT_INTERP: u64 = 3;
    const PT_NOTE: u64 = 4;
    const NT_GNU_BUILD_ID: u64 = 3;
    let at = |off: u64, len: u64| {
        let mut b = vec![0; usize::try_from(len).ok().filter(|_| len <= LIMIT)?];
        f.read_exact_at(&mut b, off).ok().map(|()| b)
    };
    let word = |b: &[u8], o: usize, n: usize| -> Option<u64> {
        let mut le = [0u8; 8];
        le[..n].copy_from_slice(b.get(o..o + n)?);
        Some(u64::from_le_bytes(le))
    };
    let head = at(0, 64)?;
    if head[..6] != *b"\x7fELF\x02\x01" {
        return None;
    }
    let (phoff, entsize, count) = (
        word(&head, 0x20, 8)?,
        word(&head, 0x36, 2)?,
        word(&head, 0x38, 2)?,
    );
    let table = at(phoff, entsize * count)?;
    let headers = table.chunks_exact(usize::try_from(entsize).ok().filter(|&n| n >= 56)?);
    let kind = |ph: &[u8]| word(ph, 0, 4);
    if !headers.clone().any(|ph| kind(ph) == Some(PT_INTERP)) {
        return None;
    }
    for ph in headers.filter(|ph| kind(ph) == Some(PT_NOTE)) {
        let notes = at(word(ph, 8, 8)?, word(ph, 32, 8)?)?;
        let mut o = 0;
        while o + 12 <= notes.len() {
            let pad = |n: u64| usize::try_from(n.next_multiple_of(4)).ok();
            let (name, desc, kind) = (
                word(&notes, o, 4)?,
                word(&notes, o + 4, 4)?,
                word(&notes, o + 8, 4)?,
            );
            let start = o + 12 + pad(name)?;
            if kind == NT_GNU_BUILD_ID && notes.get(o + 12..o + 16) == Some(b"GNU\0") {
                return notes
                    .get(start..start + usize::try_from(desc).ok()?)
                    .map(<[u8]>::to_vec);
            }
            o = start + pad(desc)?;
        }
    }
    None
}

/// The uid this process makes files as, which owns the cache.
#[cfg(target_os = "linux")]
fn owner() -> Option<u32> {
    use std::os::unix::fs::MetadataExt;
    Some(fs::metadata("/proc/self").ok()?.uid())
}

#[cfg(not(target_os = "linux"))]
fn owner() -> Option<u32> {
    None
}

/// What a run reads of `lits` (`Index::literal`, `float_literal`, `frame_arg`, `dyn_captures`,
/// `array_elem`): the tables an entry holds.
pub fn run_facts(lits: &Literals) -> Literals {
    Literals {
        widths: lits.widths.clone(),
        f32s: lits.f32s.clone(),
        frames: lits.frames.clone(),
        dyns: lits.dyns.clone(),
        elems: lits.elems.clone(),
        ..Literals::default()
    }
}

/// The run facts kept under `key`, when an intact entry of this format holds them; its use
/// refreshes its time, which eviction reads.
pub fn kept(key: &Key) -> Option<Literals> {
    let path = key.dir.join(format!("{PREFIX}{}", key.hash));
    let facts = decode(&fs::read(&path).ok()?, key)?;
    let _ = fs::File::open(&path).and_then(|f| f.set_modified(SystemTime::now()));
    Some(facts)
}

/// Keeps `lits`' run facts under `key`, unless one of their types does not read back as
/// itself. Written in a scratch directory and renamed into place, so a reader sees no entry
/// or a whole one.
pub fn keep(key: &Key, lits: &Literals) {
    let Some(bytes) = encode(key, lits) else {
        return;
    };
    let Ok(tmp) = Scratch::new(&key.dir, SCRATCH) else {
        return;
    };
    if let Ok(part) = tmp.write("entry", &bytes) {
        let _ = fs::rename(&part, key.dir.join(format!("{PREFIX}{}", key.hash)));
        super::sweep(&key.dir, Some(key.owner), true);
        evict(&key.dir, MAX_ENTRIES);
    }
}

/// Removes the least recently used entries of `dir` past `max`.
fn evict(dir: &Path, max: usize) {
    let Ok(rd) = fs::read_dir(dir) else { return };
    let mut entries: Vec<(SystemTime, PathBuf)> = (rd.flatten())
        .filter(|e| e.file_name().to_str().is_some_and(is_entry))
        .filter_map(|e| Some((e.metadata().ok()?.modified().ok()?, e.path())))
        .collect();
    entries.sort();
    for (_, p) in &entries[..entries.len().saturating_sub(max)] {
        let _ = fs::remove_file(p);
    }
}

/// Whether `name` is an entry's: the prefix and a key's 64 hex digits.
pub(super) fn is_entry(name: &str) -> bool {
    name.strip_prefix(PREFIX)
        .is_some_and(|k| k.len() == 64 && k.bytes().all(|b| b.is_ascii_hexdigit()))
}

/// The entry of `lits` under `key`: the magic, the format, the key, the run facts, then the
/// SHA-256 of all before it. `None` when a type does not read back as itself.
fn encode(key: &Key, lits: &Literals) -> Option<Vec<u8>> {
    let mut out = Out(MAGIC.to_vec());
    out.0.extend_from_slice(&FORMAT.to_le_bytes());
    out.0.extend_from_slice(key.hash.as_bytes());
    let mut widths: Vec<_> = lits.widths.iter().collect();
    widths.sort();
    out.uint(widths.len() as u64);
    for (&id, &w) in widths {
        out.id(id);
        out.uint(IntTy::ALL.iter().position(|&t| t == w).expect("a width") as u64);
    }
    let mut f32s: Vec<_> = lits.f32s.iter().copied().collect();
    f32s.sort();
    out.uint(f32s.len() as u64);
    for id in f32s {
        out.id(id);
    }
    let mut frames: Vec<_> = lits.frames.iter().collect();
    frames.sort();
    out.uint(frames.len() as u64);
    for (&id, &arg) in frames {
        out.id(id);
        out.uint(arg as u64);
    }
    let mut dyns: Vec<_> = lits.dyns.iter().collect();
    dyns.sort();
    out.uint(dyns.len() as u64);
    for (&id, tys) in dyns {
        out.id(id);
        out.uint(tys.len() as u64);
        for t in tys {
            out.ty(t)?;
        }
    }
    let mut elems: Vec<_> = lits.elems.iter().collect();
    elems.sort();
    out.uint(elems.len() as u64);
    for (&id, t) in elems {
        out.id(id);
        out.ty(t)?;
    }
    let mut h = Sha256::default();
    h.update(&out.0);
    out.0.extend_from_slice(h.hex().as_bytes());
    Some(out.0)
}

/// The run facts of entry `bytes` under `key`; `None` for a torn, altered, other-format or
/// other-key entry.
fn decode(bytes: &[u8], key: &Key) -> Option<Literals> {
    let (body, sum) = bytes.split_at_checked(bytes.len().checked_sub(64)?)?;
    let mut h = Sha256::default();
    h.update(body);
    if h.hex().as_bytes() != sum {
        return None;
    }
    let rest = body.strip_prefix(MAGIC)?;
    let rest = rest.strip_prefix(&FORMAT.to_le_bytes()[..])?;
    let mut r = In(rest.strip_prefix(key.hash.as_bytes())?);
    let widths = (0..r.uint()?)
        .map(|_| Some((r.id()?, *IntTy::ALL.get(r.uint()? as usize)?)))
        .collect::<Option<_>>()?;
    let f32s = (0..r.uint()?).map(|_| r.id()).collect::<Option<_>>()?;
    let frames = (0..r.uint()?)
        .map(|_| Some((r.id()?, usize::try_from(r.uint()?).ok()?)))
        .collect::<Option<_>>()?;
    let dyns = (0..r.uint()?)
        .map(|_| {
            let id = r.id()?;
            let tys = (0..r.uint()?).map(|_| r.ty()).collect::<Option<_>>()?;
            Some((id, tys))
        })
        .collect::<Option<_>>()?;
    let elems = (0..r.uint()?)
        .map(|_| Some((r.id()?, r.ty()?)))
        .collect::<Option<_>>()?;
    r.0.is_empty().then(|| Literals {
        widths,
        f32s,
        frames,
        dyns,
        elems,
        ..Literals::default()
    })
}

/// An entry being written.
struct Out(Vec<u8>);

impl Out {
    /// `n` in LEB128.
    fn uint(&mut self, mut n: u64) {
        while n >= 0x80 {
            self.0.push(n as u8 | 0x80);
            n >>= 7;
        }
        self.0.push(n as u8);
    }

    fn id(&mut self, id: ExprId) {
        self.uint(u64::from(id.item.0));
        self.uint(u64::from(id.local));
    }

    /// `t` as Core W text, when it reads back as `t`.
    fn ty(&mut self, t: &Ty) -> Option<()> {
        let text = t.to_string();
        (crate::syntax::parse_ty_text(&text).as_ref() == Some(t)).then_some(())?;
        self.uint(text.len() as u64);
        self.0.extend_from_slice(text.as_bytes());
        Some(())
    }
}

/// An entry being read.
struct In<'a>(&'a [u8]);

impl In<'_> {
    fn uint(&mut self) -> Option<u64> {
        let mut n = 0u64;
        for shift in (0..64).step_by(7) {
            let (&b, rest) = self.0.split_first()?;
            self.0 = rest;
            n |= u64::from(b & 0x7f).checked_shl(shift)?;
            if b < 0x80 {
                return Some(n);
            }
        }
        None
    }

    fn id(&mut self) -> Option<ExprId> {
        let item = ItemId(u32::try_from(self.uint()?).ok()?);
        let local = u32::try_from(self.uint()?).ok()?;
        Some(ExprId { item, local })
    }

    fn ty(&mut self) -> Option<Ty> {
        let n = usize::try_from(self.uint()?).ok()?;
        let (text, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        crate::syntax::parse_ty_text(std::str::from_utf8(text).ok()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;
    use std::time::Duration;

    /// Files read from a map; every directory in package `p` (rooted at `/p`) when `.1`, else in
    /// none.
    struct Files(HashMap<&'static str, &'static str>, bool);

    impl Loader for Files {
        fn load(&self, path: &Path) -> Option<String> {
            self.0.get(path.to_str()?).map(|t| t.to_string())
        }

        fn package(&self, _: &Path) -> Option<PackageRoot> {
            self.1.then(|| PackageRoot {
                name: "p".into(),
                root: PathBuf::from("/p"),
                sub: Vec::new(),
                unsafe_modules: Vec::new(),
                deps: Default::default(),
            })
        }
    }

    /// What a key is made of: the texts behind `util.weir` and `other.weir` (`util`), whether
    /// `gone.weir` is found, whether directories are in a package, the file read (`read`) and
    /// the directory asked (`dir`), and `digest`'s own inputs.
    #[derive(Clone, Copy)]
    struct Case {
        util: &'static str,
        gone: Option<&'static str>,
        package: bool,
        read: &'static str,
        dir: &'static str,
        binary: [u8; 2],
        vars: [Option<&'static str>; KEY_VARS.len()],
        opts: LoadOptions,
        path: &'static str,
        src: &'static str,
    }

    const CASE: Case = Case {
        util: "fn f() {}",
        gone: None,
        package: true,
        read: "util.weir",
        dir: "a",
        binary: [1, 2],
        vars: [None; KEY_VARS.len()],
        opts: LoadOptions {
            headers: false,
            library: false,
            std: crate::surface::StdLoad::Reached,
            partial: crate::surface::Partial::Dropped,
        },
        path: "main.weir",
        src: "fn main() {}",
    };

    fn hash(c: Case) -> String {
        let mut m = HashMap::from([("util.weir", c.util), ("other.weir", c.util)]);
        m.extend(c.gone.map(|g| ("gone.weir", g)));
        let files = Files(m, c.package);
        let r = Recorder::new(&files);
        r.load(Path::new(c.read));
        r.load(Path::new("gone.weir"));
        r.package(Path::new(c.dir));
        let vars = c.vars.map(|v| v.map(OsString::from));
        r.digest(&c.binary, &vars, c.path, c.src, c.opts)
    }

    #[test]
    fn every_input_of_the_load_and_the_binary_are_in_the_key() {
        let base = hash(CASE);
        assert_eq!(hash(CASE), base);
        let mut cases = vec![
            (
                Case {
                    util: "fn g() {}",
                    ..CASE
                },
                "a text",
            ),
            (
                Case {
                    gone: Some(""),
                    ..CASE
                },
                "a file found",
            ),
            (
                Case {
                    package: false,
                    ..CASE
                },
                "a package",
            ),
            (
                Case {
                    read: "other.weir",
                    ..CASE
                },
                "the path read",
            ),
            (Case { dir: "b", ..CASE }, "the directory asked"),
            (
                Case {
                    binary: [1, 3],
                    ..CASE
                },
                "the binary",
            ),
            (
                Case {
                    path: "app.weir",
                    ..CASE
                },
                "the entry's path",
            ),
            (
                Case {
                    src: "fn main() { }",
                    ..CASE
                },
                "the entry's text",
            ),
        ];
        let lib = LoadOptions {
            library: true,
            ..CASE.opts
        };
        cases.push((Case { opts: lib, ..CASE }, "the options"));
        for (i, name) in KEY_VARS.iter().enumerate() {
            let mut vars = CASE.vars;
            vars[i] = Some("");
            cases.push((Case { vars, ..CASE }, name));
        }
        for (c, what) in cases {
            assert_ne!(hash(c), base, "{what}");
        }
    }

    /// The test binary, linked as `weir` is, carries a GNU build id (20 bytes, SHA-1).
    #[cfg(target_os = "linux")]
    #[test]
    fn the_running_binary_has_a_build_id() {
        assert_eq!(binary().map(|id| id.len()), Some(20));
    }

    /// An ELF image of program headers `kinds` (`PT_NOTE` holding build id `id`).
    fn image(kinds: &[u32], id: &[u8; 4]) -> Vec<u8> {
        let mut b = vec![0u8; 64];
        b[..6].copy_from_slice(b"\x7fELF\x02\x01");
        b[0x20..0x28].copy_from_slice(&64u64.to_le_bytes());
        b[0x36..0x38].copy_from_slice(&56u16.to_le_bytes());
        b[0x38..0x3a].copy_from_slice(&(kinds.len() as u16).to_le_bytes());
        let notes = 64 + 56 * kinds.len() as u64;
        for &k in kinds {
            let mut ph = [0u8; 56];
            ph[..4].copy_from_slice(&k.to_le_bytes());
            ph[8..16].copy_from_slice(&notes.to_le_bytes());
            ph[32..40].copy_from_slice(&20u64.to_le_bytes());
            b.extend_from_slice(&ph);
        }
        for w in [4u32, 4, 3] {
            b.extend_from_slice(&w.to_le_bytes());
        }
        b.extend_from_slice(b"GNU\0");
        b.extend_from_slice(id);
        b
    }

    /// The build id is read only from an executable naming an interpreter: the loader, or an
    /// image whose program headers have no `PT_INTERP`, has none to tell the running weir by.
    #[test]
    fn only_an_image_with_an_interpreter_has_a_build_id() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let id = |kinds: &[u32]| {
            let p = tmp.write(&format!("elf{}", kinds.len()), &image(kinds, b"wxyz"));
            build_id(&fs::File::open(p.expect("write")).expect("open"))
        };
        assert_eq!(id(&[3, 4]), Some(b"wxyz".to_vec()));
        assert_eq!(id(&[4]), None);
        let loader = Path::new("/lib64/ld-linux-x86-64.so.2");
        if let Ok(f) = fs::File::open(loader) {
            assert_eq!(build_id(&f), None, "{}", loader.display());
        }
    }

    #[test]
    fn eviction_removes_the_least_recently_used_entries_past_the_bound() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let names: Vec<String> = (0..4).map(|i| format!("{PREFIX}{i:064x}")).collect();
        let old = SystemTime::now() - Duration::from_secs(3600);
        for (i, n) in names.iter().enumerate() {
            let p = tmp.write(n, b"x").expect("write");
            let f = fs::File::options().write(true).open(&p).expect("open");
            f.set_modified(old + Duration::from_secs(i as u64))
                .expect("touch");
        }
        tmp.write("check-other", b"x").expect("write");
        evict(tmp.path(), 2);
        let mut left: Vec<String> = (fs::read_dir(tmp.path()).expect("read").flatten())
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .collect();
        left.sort();
        assert_eq!(left, [&names[2], &names[3], "check-other"]);
    }

    /// A key `n` whose entry is in `dir`.
    fn key(n: u8, dir: &Path) -> Key {
        Key {
            hash: format!("{n:064x}"),
            dir: dir.to_path_buf(),
            owner: owner().unwrap_or(0),
        }
    }

    /// Run facts with one row in every table.
    fn facts() -> Literals {
        let id = |local| ExprId {
            item: ItemId(3),
            local,
        };
        Literals {
            widths: [(id(1), IntTy::U8), (id(300), IntTy::Isize)]
                .into_iter()
                .collect(),
            f32s: [id(2)].into_iter().collect(),
            frames: [(id(4), 2)].into_iter().collect(),
            dyns: [(id(5), vec![Ty::Int, Ty::Bool])].into_iter().collect(),
            elems: [(id(6), Ty::Fixed(IntTy::U16))].into_iter().collect(),
            ..Literals::default()
        }
    }

    #[test]
    fn an_entry_reads_back_and_a_changed_one_is_a_miss() {
        let (k, lits) = (key(7, Path::new("")), facts());
        let bytes = encode(&k, &lits).expect("every type reads back");
        assert_eq!(decode(&bytes, &k), Some(lits.clone()));
        assert_eq!(decode(&bytes, &key(8, Path::new(""))), None);
        assert_eq!(decode(&bytes[..bytes.len() - 1], &k), None);
        let mut flipped = bytes.clone();
        flipped[MAGIC.len() + 4 + 64] ^= 1;
        assert_eq!(decode(&flipped, &k), None);
        // Bytes past the last table, the checksum made to match, are no entry of this format.
        let mut longer = bytes[..bytes.len() - 64].to_vec();
        longer.push(0);
        let mut h = Sha256::default();
        h.update(&longer);
        longer.extend_from_slice(h.hex().as_bytes());
        assert_eq!(decode(&longer, &k), None);
        let error = Literals {
            elems: [(ExprId::default(), Ty::Error)].into_iter().collect(),
            ..lits
        };
        assert_eq!(encode(&k, &error), None, "`Error` prints as no type");
    }

    /// A read entry's time is refreshed, which eviction reads as its use.
    #[test]
    fn a_read_refreshes_the_entry() {
        let tmp = Scratch::in_temp(SCRATCH).expect("scratch");
        let k = key(9, tmp.path());
        keep(&k, &facts());
        let path = tmp.path().join(format!("{PREFIX}{}", k.hash));
        let old = SystemTime::now() - Duration::from_secs(3600);
        let f = fs::File::options().write(true).open(&path).expect("open");
        f.set_modified(old).expect("age");
        assert_eq!(kept(&k), Some(facts()));
        let now = fs::metadata(&path)
            .and_then(|m| m.modified())
            .expect("mtime");
        assert!(now > old + Duration::from_secs(60), "{now:?}");
    }
}
