//! The kept check (docs/state-machines.md F-Checks): what a run reads of an accepted check,
//! kept in the per-user cache under a key of the running binary and every input of the
//! program's load, so a later run of the same program by the same binary skips the check, which
//! is a function of the program alone (core.md §3.7). Every failure to read or write an entry
//! is a miss, never an error. Under the same load's key the module keeps the check's certified
//! instance checks (`units`), a native build's products (`build`) and interpreted test outcomes
//! (`outcomes`); each is a sealed entry of the per-user cache (`crate::cache`).

pub(crate) mod build;
pub(crate) mod outcomes;
mod units;
pub(crate) use units::report;

pub(crate) fn embedded(prog: &crate::syntax::Program, opts: LoadOptions) -> Option<Literals> {
    if opts.headers || std::env::var_os("WEIR_SCHEMA_MUTANT").is_some() {
        return None;
    }
    crate::check::embedded_facts(prog)
}

use std::cell::RefCell;
use std::ffi::OsString;
use std::path::{Path, PathBuf};

use crate::cache::{CHECK as PREFIX, read_entry as read, write_entry};
use crate::cache::{binary, cache_dir, enabled, field, maybe, owner, seal, tidy, unseal};
use crate::check::{Literals, decode_facts, encode_run_facts};
use crate::sha256::Sha256;
use crate::surface::{LoadOptions, Loader, PackageRoot};

/// The entry layout's version: bumped when it, or what of `Literals` a run reads, changes.
const FORMAT: u32 = 2;
const MAGIC: &[u8] = b"weir-check\n";
/// Entries kept at most: a write past it removes the least recently used.
const MAX_ENTRIES: usize = 1024;
/// `0` turns the cache off (docs/commands.md).
const SWITCH: &str = "WEIR_CHECK_CACHE";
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

impl Key {
    /// The key's 64 hex digits: the binary and every input of the program's load.
    fn hash(&self) -> &str {
        &self.hash
    }
}

/// Whether the cache is on: neither switched off nor under a schema build's recording.
fn on() -> bool {
    enabled(SWITCH)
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

/// The run facts kept under `key`, when an intact entry of this format holds them; its use
/// refreshes its time, which eviction reads.
pub fn kept(key: &Key) -> Option<Literals> {
    decode(&read(&key.dir.join(format!("{PREFIX}{}", key.hash)))?, key)
}

/// Keeps `lits`' run facts under `key`, unless one of their types does not read back as
/// itself.
pub fn keep(key: &Key, lits: &Literals) {
    if let Some(bytes) = encode(key, lits)
        && write_entry(&key.dir, PREFIX, &key.hash, &bytes)
    {
        tidy(&key.dir, key.owner, PREFIX, MAX_ENTRIES);
    }
}

/// The entry of `lits` under `key`: the magic, the format, the key, the run facts, then the
/// SHA-256 of all before it. `None` when a type does not read back as itself.
fn encode(key: &Key, lits: &Literals) -> Option<Vec<u8>> {
    let mut head = MAGIC.to_vec();
    head.extend_from_slice(&FORMAT.to_le_bytes());
    head.extend_from_slice(key.hash.as_bytes());
    Some(seal(encode_run_facts(head, lits)?))
}

/// The run facts of entry `bytes` under `key`; `None` for a torn, altered, other-format or
/// other-key entry.
fn decode(bytes: &[u8], key: &Key) -> Option<Literals> {
    let rest = unseal(bytes)?.strip_prefix(MAGIC)?;
    let rest = rest.strip_prefix(&FORMAT.to_le_bytes()[..])?;
    decode_facts(rest.strip_prefix(key.hash.as_bytes())?)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{SCRATCH, Scratch};
    use crate::syntax::{ExprId, IntTy, ItemId, Ty};
    use std::collections::HashMap;
    use std::fs;
    use std::time::{Duration, SystemTime};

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
            imports: false,
            std: crate::surface::StdLoad::Reached,
            partial: crate::surface::Partial::Dropped,
            blessing: false,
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
            exprs: [(
                id(7),
                Ty::Named("Option".into(), None, vec![Ty::Param("T".into())]),
            )]
            .into_iter()
            .collect(),
            lets: [(id(8), "pool#2".into())].into_iter().collect(),
            entailed: [(id(9), true), (id(10), false)].into_iter().collect(),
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
        assert_eq!(decode(&seal(longer), &k), None);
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
