//! The generator of std::ucd's and std::width's tables, and of the programs probing them
//! (tests/std/ucd_tables.weir, tests/std/width_tables.weir), from the Unicode Character
//! Database files in tests/unicode/ucd/ (their README says where each comes from). tests/unicode.rs
//! runs it; tests/native.rs reads `ucd_every` and `width_every`.
//!
//! std::ucd's data are regex-syntax 0.8.12's `unicode_tables` (ucd-generate 0.3.1's
//! `general-category`, `script`, `script-extension`, `age`, `property-bool`, `perl-word`,
//! `grapheme-cluster-break`, `word-break`, `sentence-break`, `case-folding-simple --all-pairs`,
//! `property-names`, `property-values`), here as partitions of the code space rather than one
//! range list a value. std::width's are unicode-width 0.2.3's, by its `scripts/unicode.py`'s
//! rules (lib.rs "Rules for determining width"), each rule's step named below.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::path::Path;
use std::sync::LazyLock;

const ROOT: &str = env!("CARGO_MANIFEST_DIR");
pub const UCD_MODULE: &str = "std/ucd.weir";
pub const WIDTH_MODULE: &str = "std/width.weir";
pub const UCD_PROBES: &str = "tests/std/ucd_tables.weir";
pub const WIDTH_PROBES: &str = "tests/std/width_tables.weir";
/// The line of a module after which everything is generated.
const MARK: &str = "// Tables written by `just unicode --write`: edit selfhost/unicode/, not them.";
/// The prefix of a module's header line naming the Unicode version.
const HEADER: &str = "// Unicode ";
const N: u32 = 0x11_0000;

// ---------------------------------------------------------------------------------------------
// Reading the UCD files

/// The Unicode version of the files, which must be the toolchain's (`char::UNICODE_VERSION`).
pub fn version() -> String {
    let (a, b, c) = char::UNICODE_VERSION;
    format!("{a}.{b}.{c}")
}

/// The text of UCD file `name`.
fn text(name: &str) -> String {
    let path = Path::new(ROOT).join("tests/unicode/ucd").join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

/// The data lines of UCD file `name`, each split at `;` into trimmed fields. The first line
/// names the file and its version (`# Scripts-18.0.0.txt`), which must be the toolchain's.
fn data(name: &str) -> Vec<Vec<String>> {
    let t = text(name);
    let mut lines = t.lines();
    let head = lines.next().unwrap_or_default();
    if head.bytes().any(|b| b.is_ascii_digit()) {
        let want = format!("-{}.txt", version());
        assert!(
            head.ends_with(&want),
            "{name} is `{head}`, not Unicode {}",
            version()
        );
    }
    (lines.filter(|l| !l.trim().is_empty()))
        .map(|l| l.split(';').map(|f| f.trim().to_string()).collect())
        .collect()
}

fn hex(s: &str) -> u32 {
    u32::from_str_radix(s.trim(), 16).unwrap_or_else(|_| panic!("not hex: {s:?}"))
}

/// The code points `0041` or `0041..005A` names.
fn cps(field: &str) -> std::ops::RangeInclusive<u32> {
    match field.split_once("..") {
        Some((a, b)) => hex(a)..=hex(b),
        None => hex(field)..=hex(field),
    }
}

/// The code points each value of the property file `name` lists (field 1, or field 2 too
/// when `with_value`: DerivedCoreProperties's `InCB; Linker`), in file order of first mention.
fn listed(name: &str) -> BTreeMap<String, BTreeSet<u32>> {
    let mut out: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
    for f in data(name) {
        out.entry(f[1].clone()).or_default().extend(cps(&f[0]));
    }
    out
}

/// One value per code point: `default`, then each line of `name` naming a value `value_of` knows.
fn partition(name: &str, default: u16, value_of: impl Fn(&str) -> u16) -> Vec<u16> {
    let mut v = vec![default; N as usize];
    for f in data(name) {
        let x = value_of(&f[1]);
        for u in cps(&f[0]) {
            v[u as usize] = x;
        }
    }
    v
}

/// UAX44-LM3 as regex-syntax 0.8.12's `symbolic_name_normalize`: ASCII lowercase, ` `, `_`
/// and `-` dropped, a leading `is` dropped (but `isc` stays), non-ASCII bytes dropped.
pub fn normalize(x: &[u8]) -> Vec<u8> {
    let is = x.len() >= 2 && x[..2].eq_ignore_ascii_case(b"is");
    let mut out: Vec<u8> = (x[if is { 2 } else { 0 }..].iter())
        .filter(|&&b| b != b' ' && b != b'_' && b != b'-' && b <= 0x7F)
        .map(u8::to_ascii_lowercase)
        .collect();
    if is && out == b"c" {
        out = b"isc".to_vec();
    }
    out
}

/// A property's values as PropertyValueAliases.txt lists them, in file order: each value's
/// names (short, long, any others), the long one canonical.
fn value_aliases(prop: &str) -> Vec<Vec<String>> {
    (data("PropertyValueAliases.txt").into_iter())
        .filter(|f| f[0] == prop)
        .map(|f| f[1..].iter().filter(|s| !s.is_empty()).cloned().collect())
        .collect()
}

// ---------------------------------------------------------------------------------------------
// std::ucd's data

/// General_Category values in std::ucd's `GeneralCategory` order (UAX44 table 12's), by short
/// name; then the groups, whose ids follow.
pub const GC: [&str; 30] = [
    "Lu", "Ll", "Lt", "Lm", "Lo", "Mn", "Mc", "Me", "Nd", "Nl", "No", "Pc", "Pd", "Ps", "Pe", "Pi",
    "Pf", "Po", "Sm", "Sc", "Sk", "So", "Zs", "Zl", "Zp", "Cc", "Cf", "Cs", "Co", "Cn",
];
const GC_GROUPS: [&str; 8] = ["C", "L", "LC", "M", "N", "P", "S", "Z"];

/// The properties std::ucd answers by value, by PropertyAliases.txt short name, with the code
/// std::ucd's name table gives each; a binary property's code is its number.
const BY_VALUE: [(&str, u8); 7] = [
    ("gc", 0xF0),
    ("sc", 0xF1),
    ("scx", 0xF2),
    ("age", 0xF3),
    ("GCB", 0xF4),
    ("WB", 0xF5),
    ("SB", 0xF6),
];
/// The name table's code for a property std::ucd has no data for.
const OTHER_PROPERTY: u8 = 0xFF;

/// Everything std::ucd says, per code point and per name.
pub struct Ucd {
    /// General_Category, as an index of `GC`.
    pub gc: Vec<u16>,
    /// Script, as a number of `scripts`.
    pub sc: Vec<u16>,
    /// Script_Extensions: the sorted script numbers of each code point.
    pub scx: Vec<Vec<u8>>,
    /// Age: 0 unassigned, else 1 + an index of `ages`.
    pub age: Vec<u16>,
    pub ages: Vec<(u8, u8)>,
    pub gcb: Vec<u16>,
    pub wb: Vec<u16>,
    pub sb: Vec<u16>,
    /// The names of each value of sc, GCB, WB, SB: PropertyValueAliases.txt's lines in order.
    pub scripts: Vec<Vec<String>>,
    pub gcbs: Vec<Vec<String>>,
    pub wbs: Vec<Vec<String>>,
    pub sbs: Vec<Vec<String>>,
    pub gcs: Vec<Vec<String>>,
    /// The binary properties, by long name, sorted, with their members.
    pub bools: Vec<(String, BTreeSet<u32>)>,
    pub word: BTreeSet<u32>,
    /// Simple case folding (CaseFolding.txt statuses C and S), and each scalar's orbit's next
    /// member above it, wrapping to the least.
    pub fold: BTreeMap<u32, u32>,
    pub orbit_next: BTreeMap<u32, u32>,
}

/// The number of the value of `aliases` whose names hold `name`.
fn value_number(aliases: &[Vec<String>], name: &str) -> u16 {
    let i = aliases.iter().position(|a| a.iter().any(|x| x == name));
    u16::try_from(i.unwrap_or_else(|| panic!("no value {name}"))).unwrap()
}

impl Ucd {
    fn load() -> Ucd {
        let gcs = value_aliases("gc");
        let gc_of =
            |short: &str| u16::try_from(GC.iter().position(|&g| g == short).unwrap()).unwrap();
        let all: BTreeSet<&str> = gcs.iter().map(|a| a[0].as_str()).collect();
        let want: BTreeSet<&str> = GC.iter().chain(&GC_GROUPS).copied().collect();
        assert_eq!(
            all, want,
            "General_Category's values changed: update GC and GeneralCategory"
        );
        let gc = partition("DerivedGeneralCategory.txt", gc_of("Cn"), gc_of);

        let scripts = value_aliases("sc");
        assert!(scripts.len() < 256, "a script number is a byte");
        let sc = partition("Scripts.txt", value_number(&scripts, "Unknown"), |s| {
            value_number(&scripts, s)
        });
        let mut scx: Vec<Vec<u8>> = sc.iter().map(|&s| vec![s as u8]).collect();
        for f in data("ScriptExtensions.txt") {
            let mut set: Vec<u8> = (f[1].split_whitespace())
                .map(|s| value_number(&scripts, s) as u8)
                .collect();
            set.sort_unstable();
            for u in cps(&f[0]) {
                scx[u as usize] = set.clone();
            }
        }

        let mut ages: Vec<(u8, u8)> = (value_aliases("age").iter())
            .filter(|a| a[0] != "NA")
            .map(|a| {
                let (x, y) = a[0].split_once('.').expect("an age is major.minor");
                (x.parse().unwrap(), y.parse().unwrap())
            })
            .collect();
        ages.sort_unstable();
        let age = partition("DerivedAge.txt", 0, |s| {
            let (x, y) = s.split_once('.').unwrap();
            let v = (x.parse().unwrap(), y.parse().unwrap());
            1 + u16::try_from(ages.iter().position(|&a| a == v).unwrap()).unwrap()
        });

        let gcbs = value_aliases("GCB");
        let wbs = value_aliases("WB");
        let sbs = value_aliases("SB");
        let breaks = |file: &str, vals: &[Vec<String>]| {
            partition(file, value_number(vals, "Other"), |s| value_number(vals, s))
        };
        let gcb = breaks("GraphemeBreakProperty.txt", &gcbs);
        let wb = breaks("WordBreakProperty.txt", &wbs);
        let sb = breaks("SentenceBreakProperty.txt", &sbs);

        // ucd-generate's `property-bool` reads these four files. Indic_Conjunct_Break is an
        // enumerated property it reads as a binary one named `InCB`, which no name reaches
        // (regex-syntax resolves `InCB` to `Indic_Conjunct_Break` and finds no table): left out.
        let mut bools: BTreeMap<String, BTreeSet<u32>> = BTreeMap::new();
        for file in [
            "PropList.txt",
            "DerivedCoreProperties.txt",
            "emoji-data.txt",
            "DerivedBinaryProperties.txt",
        ] {
            for (name, set) in listed(file) {
                if name != "InCB" {
                    bools.entry(name).or_default().extend(set);
                }
            }
        }
        let bools: Vec<(String, BTreeSet<u32>)> = bools.into_iter().collect();
        assert!(
            bools.len() < 0xF0,
            "a binary property's code is below the by-value codes"
        );

        // UTS #18 Annex C's \w, which ucd-generate's `perl-word` writes.
        let has = |name: &str| &bools.iter().find(|(n, _)| n == name).unwrap().1;
        let word: BTreeSet<u32> = (0..N)
            .filter(|&u| {
                let g = GC[gc[u as usize] as usize];
                has("Alphabetic").contains(&u)
                    || matches!(g, "Mn" | "Mc" | "Me" | "Nd" | "Pc")
                    || has("Join_Control").contains(&u)
            })
            .collect();

        let mut fold = BTreeMap::new();
        for f in data("CaseFolding.txt") {
            if f[1] == "C" || f[1] == "S" {
                fold.insert(hex(&f[0]), hex(&f[2]));
            }
        }
        let mut orbits: BTreeMap<u32, BTreeSet<u32>> = BTreeMap::new();
        for (&from, &to) in &fold {
            orbits.entry(to).or_default().extend([from, to]);
        }
        let mut orbit_next = BTreeMap::new();
        for set in orbits.values() {
            let v: Vec<u32> = set.iter().copied().collect();
            for (i, &x) in v.iter().enumerate() {
                orbit_next.insert(x, v[(i + 1) % v.len()]);
            }
        }
        Ucd {
            gc,
            sc,
            scx,
            age,
            ages,
            gcb,
            wb,
            sb,
            scripts,
            gcbs,
            wbs,
            sbs,
            gcs,
            bools,
            word,
            fold,
            orbit_next,
        }
    }

    /// The members of General_Category group `short` (`L`, `LC`, …): which of `GC`.
    fn gc_group(short: &str) -> u32 {
        (GC.iter().enumerate())
            .filter(|(_, g)| match short {
                "LC" => matches!(**g, "Lu" | "Ll" | "Lt"),
                _ => g.starts_with(short),
            })
            .fold(0, |m, (i, _)| m | 1 << i)
    }
}

/// The UCD, read once.
pub fn ucd() -> &'static Ucd {
    static U: LazyLock<Ucd> = LazyLock::new(Ucd::load);
    &U
}

// ---------------------------------------------------------------------------------------------
// Encodings

fn le16(v: usize) -> [u8; 2] {
    u16::try_from(v).expect("fits 16 bits").to_le_bytes()
}

fn le24(v: u32) -> [u8; 3] {
    assert!(v < 1 << 24);
    let [a, b, c, _] = v.to_le_bytes();
    [a, b, c]
}

/// A partition of the code space (std::ucd's `value`): records of a first code point and a
/// value, 24 and 16 bits, sorted, the first at 0, each running to the next's first.
fn partition_bytes(v: &[u16]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut last = None;
    for (u, &x) in v.iter().enumerate() {
        if last != Some(x) {
            out.extend(le24(u as u32));
            out.extend(x.to_le_bytes());
            last = Some(x);
        }
    }
    assert!(out.len() / 5 < 1 << 16, "value's search takes 16 halvings");
    out
}

/// The maximal ranges of `set`'s scalar values (surrogates left out), as (first, last).
fn ranges(set: impl IntoIterator<Item = u32>) -> Vec<(u32, u32)> {
    let mut out: Vec<(u32, u32)> = Vec::new();
    for u in set {
        if (0xD800..=0xDFFF).contains(&u) {
            continue;
        }
        match out.last_mut() {
            Some((_, hi)) if *hi + 1 == u => *hi = u,
            _ => out.push((u, u)),
        }
    }
    out
}

/// Ranges as 24-bit (first, last) pairs (std::ucd's `in_ranges`).
fn range_bytes(r: &[(u32, u32)]) -> Vec<u8> {
    r.iter()
        .flat_map(|&(a, b)| [le24(a), le24(b)])
        .flatten()
        .collect()
}

/// A table of variable-length entries, binary searched (std::ucd's `entry`): a 16-bit count,
/// then each entry's 16-bit offset from the table's start, then the entries.
fn entries(es: &[Vec<u8>]) -> Vec<u8> {
    let mut out = le16(es.len()).to_vec();
    let mut at = 2 + 2 * es.len();
    for e in es {
        out.extend(le16(at));
        at += e.len();
    }
    out.extend(es.concat());
    assert!(out.len() < 1 << 16, "an offset is 16 bits");
    out
}

/// `s` as a length-prefixed byte string.
fn counted(s: &str) -> Vec<u8> {
    let mut e = vec![u8::try_from(s.len()).unwrap()];
    e.extend(s.as_bytes());
    e
}

/// A names table: entry `i` is value `i`'s long name, then its short name, each counted.
fn names(vals: &[Vec<String>]) -> Vec<u8> {
    let es: Vec<Vec<u8>> = vals
        .iter()
        .map(|a| [counted(&a[1]), counted(&a[0])].concat())
        .collect();
    entries(&es)
}

/// A lookup table of normalized names, sorted: each entry a counted name, then `code`'s bytes.
fn lookup(pairs: impl IntoIterator<Item = (Vec<u8>, Vec<u8>)>) -> Vec<u8> {
    let mut m: BTreeMap<Vec<u8>, Vec<u8>> = BTreeMap::new();
    for (k, v) in pairs {
        if let Some(old) = m.insert(k.clone(), v.clone()) {
            assert_eq!(old, v, "{} names two things", String::from_utf8_lossy(&k));
        }
    }
    let es: Vec<Vec<u8>> = (m.into_iter())
        .map(|(k, v)| [vec![u8::try_from(k.len()).unwrap()], k, v].concat())
        .collect();
    entries(&es)
}

/// The value-name table of a property: normalized alias → (value number, flags), flag 1 when
/// the value has a class table (regex-syntax has none for a value its file does not list).
fn value_lookup(
    vals: &[Vec<String>],
    number: impl Fn(usize) -> u8,
    listed: impl Fn(usize) -> bool,
) -> Vec<u8> {
    lookup(vals.iter().enumerate().flat_map(|(i, a)| {
        let code = vec![number(i), u8::from(listed(i))];
        a.iter()
            .map(move |n| (normalize(n.as_bytes()), code.clone()))
    }))
}

/// Records of runs of a map between scalar values (std::ucd's `run_find`): a first value (24
/// bits) and a count, then a step (1 or 2) and a 24-bit offset added modulo 2²⁴, so the count
/// values from the first at the step each map to themselves plus the offset. A value extends
/// either of the last two runs, so two runs of step 2 interleave (`Āā`: Ā→ā, ā→Ā); the record
/// holding a value is the last one starting at or before it, or the one before that.
fn runs(map: &BTreeMap<u32, u32>) -> Vec<u8> {
    let mut rs: Vec<(u32, u32, u32, u32)> = Vec::new();
    for (&u, &to) in map {
        let off = to.wrapping_sub(u) & 0xFF_FFFF;
        let n = rs.len();
        let fits = |r: &(u32, u32, u32, u32)| {
            let (first, count, step, o) = *r;
            let last = first + step * (count - 1);
            o == off
                && count < 255
                && if count == 1 {
                    u - first <= 2
                } else {
                    u - last == step
                }
        };
        match (n.checked_sub(1).filter(|&i| fits(&rs[i])))
            .or_else(|| n.checked_sub(2).filter(|&i| fits(&rs[i])))
        {
            Some(i) => {
                let r = &mut rs[i];
                if r.1 == 1 {
                    r.2 = u - r.0;
                }
                r.1 += 1;
            }
            None => rs.push((u, 1, 1, off)),
        }
    }
    assert!(rs.len() < 1 << 16, "run_find's search takes 16 halvings");
    let mut out = Vec::new();
    for (first, count, step, off) in rs {
        out.extend(le24(first));
        out.extend([count as u8, step as u8]);
        out.extend(le24(off));
    }
    out
}

/// `b` as a Weir byte string literal.
fn byte_string(b: &[u8]) -> String {
    let mut s = String::from("b\"");
    for &x in b {
        match x {
            b'"' | b'\\' => write!(s, "\\x{x:02x}").unwrap(),
            b' '..=b'~' => s.push(x as char),
            _ => write!(s, "\\x{x:02x}").unwrap(),
        }
    }
    s.push('"');
    s
}

/// A private function `name` answering the static bytes `b`.
fn table(out: &mut String, name: &str, b: &[u8]) {
    writeln!(out, "\nfn {name}() -> &[u8] {{\n    {}\n}}", byte_string(b)).unwrap();
}

/// `src`, a module as committed, with its header line rewritten and `tables` writing
/// everything after its tables line.
fn generated(src: &str, tables: impl FnOnce(&mut String)) -> String {
    let (head, _) = src.split_once(MARK).expect("the tables line");
    let mut out = String::new();
    for line in head.lines() {
        match line.starts_with(HEADER) {
            true => writeln!(out, "{HEADER}{}, from tests/unicode/ucd/.", version()),
            false => writeln!(out, "{line}"),
        }
        .unwrap();
    }
    out.push_str(MARK);
    out.push('\n');
    tables(&mut out);
    out
}

/// A Weir enum `name` of the values `vals`, each variant its long name without `_`.
fn value_enum(out: &mut String, name: &str, prop: &str, vals: &[Vec<String>]) {
    writeln!(
        out,
        "\n/// A value of Unicode's `{prop}` property: what [`{}`] answers.",
        snake(name)
    )
    .unwrap();
    writeln!(out, "pub enum {name}: copy {{").unwrap();
    for a in vals {
        writeln!(out, "    /// `{}` (`{}`).", a[1], a[0]).unwrap();
        writeln!(out, "    {},", variant(&a[1])).unwrap();
    }
    writeln!(out, "}}").unwrap();
    writeln!(out, "\nimpl Eq for {name} = DeriveEq;").unwrap();
    writeln!(out, "\nimpl {name} {{").unwrap();
    writeln!(out, "    // The value numbered `i` in the tables.").unwrap();
    writeln!(out, "    fn nth(i: u32) -> {name} {{\n        match i {{").unwrap();
    for (i, a) in vals.iter().enumerate() {
        let v = variant(&a[1]);
        match i + 1 == vals.len() {
            false => writeln!(out, "            {i} => {name}::{v},").unwrap(),
            true => writeln!(out, "            _ => {name}::{v},").unwrap(),
        }
    }
    writeln!(
        out,
        "        }}\n    }}\n\n    // The value's number in the tables."
    )
    .unwrap();
    writeln!(
        out,
        "    fn number(self) -> usize {{\n        match self {{"
    )
    .unwrap();
    for (i, a) in vals.iter().enumerate() {
        writeln!(out, "            {name}::{} => {i},", variant(&a[1])).unwrap();
    }
    writeln!(out, "        }}\n    }}").unwrap();
    writeln!(
        out,
        "\n    /// The value's long name, as PropertyValueAliases.txt spells it (`{}`).",
        vals[0][1]
    )
    .unwrap();
    let t = format!("{}_names", snake(name));
    writeln!(
        out,
        "    pub fn name(self) -> &[u8] {{\n        long_name({t}(), self.number())\n    }}"
    )
    .unwrap();
    writeln!(out, "\n    /// The value's short name (`{}`).", vals[0][0]).unwrap();
    writeln!(
        out,
        "    pub fn short_name(self) -> &[u8] {{\n        short_name({t}(), self.number())\n    }}"
    )
    .unwrap();
    writeln!(out, "}}").unwrap();
}

fn variant(long: &str) -> String {
    long.replace('_', "")
}

/// `GraphemeClusterBreak` → `grapheme_cluster_break`.
fn snake(name: &str) -> String {
    let mut s = String::new();
    for (i, c) in name.chars().enumerate() {
        if c.is_ascii_uppercase() && i > 0 {
            s.push('_');
        }
        s.push(c.to_ascii_lowercase());
    }
    s
}

/// `src`, std/ucd.weir as committed, with its header line and generated part rewritten.
pub fn ucd_module(src: &str) -> String {
    let u = ucd();
    generated(src, |out| {
        let gc_ordered: Vec<Vec<String>> = (GC.iter())
            .map(|g| u.gcs.iter().find(|a| a[0] == *g).unwrap().clone())
            .collect();
        value_enum(out, "GeneralCategory", "General_Category", &gc_ordered);
        value_enum(
            out,
            "GraphemeClusterBreak",
            "Grapheme_Cluster_Break",
            &u.gcbs,
        );
        value_enum(out, "WordBreak", "Word_Break", &u.wbs);
        value_enum(out, "SentenceBreak", "Sentence_Break", &u.sbs);
        writeln!(
            out,
            "\n// The number of binary properties.\nconst BINARY_COUNT: usize = {};",
            u.bools.len()
        )
        .unwrap();
        writeln!(
            out,
            "\n// The number of scripts.\nconst SCRIPT_COUNT: usize = {};",
            u.scripts.len()
        )
        .unwrap();

        table(out, "gc_part", &partition_bytes(&u.gc));
        table(out, "script_part", &partition_bytes(&u.sc));
        // Script_Extensions: a set of one script is the script's number, a larger one a
        // number past the scripts, its members in `scx_sets`.
        let mut sets: Vec<Vec<u8>> = Vec::new();
        let ids: Vec<u16> = (u.scx.iter())
            .map(|s| match s.len() {
                1 => u16::from(s[0]),
                _ => {
                    let i = sets.iter().position(|x| x == s).unwrap_or_else(|| {
                        sets.push(s.clone());
                        sets.len() - 1
                    });
                    u16::try_from(u.scripts.len() + i).unwrap()
                }
            })
            .collect();
        table(out, "scx_part", &partition_bytes(&ids));
        table(out, "scx_sets", &entries(&sets));
        table(out, "age_part", &partition_bytes(&u.age));
        let ages: Vec<u8> = u.ages.iter().flat_map(|&(a, b)| [a, b]).collect();
        table(out, "ages", &ages);
        table(out, "gcb_part", &partition_bytes(&u.gcb));
        table(out, "wb_part", &partition_bytes(&u.wb));
        table(out, "sb_part", &partition_bytes(&u.sb));

        let mut all = Vec::new();
        let mut at = Vec::new();
        for (_, set) in &u.bools {
            at.extend(le16(all.len()));
            all.extend(ranges(set.iter().copied()));
        }
        at.extend(le16(all.len()));
        table(out, "binary_at", &at);
        table(out, "binary_ranges", &range_bytes(&all));
        table(
            out,
            "word_ranges",
            &range_bytes(&ranges(u.word.iter().copied())),
        );
        table(out, "fold_runs", &runs(&u.fold));
        table(out, "orbit_runs", &runs(&u.orbit_next));

        // Names. A property's code: its binary property number, or a by-value kind.
        let props = data("PropertyAliases.txt");
        let code_of = |long: &str, short: &str| {
            if let Some(i) = u.bools.iter().position(|(n, _)| n == long) {
                return i as u8;
            }
            (BY_VALUE.iter().find(|(s, _)| *s == short)).map_or(OTHER_PROPERTY, |&(_, c)| c)
        };
        for (n, _) in &u.bools {
            assert!(
                props.iter().any(|f| f[1] == *n),
                "{n} is no property's long name"
            );
        }
        table(
            out,
            "property_names",
            &lookup(props.iter().flat_map(|f| {
                let code = vec![code_of(&f[1], &f[0])];
                f.iter()
                    .filter(|s| !s.is_empty())
                    .map(move |n| (normalize(n.as_bytes()), code.clone()))
            })),
        );
        let binary: Vec<Vec<String>> = (u.bools.iter())
            .map(|(n, _)| {
                let f = props.iter().find(|f| f[1] == *n).unwrap();
                vec![f[0].clone(), f[1].clone()]
            })
            .collect();
        table(out, "binary_names", &names(&binary));

        // General_Category: values in `GC`'s order, then the groups.
        let gc_number = |short: &str| {
            GC.iter()
                .chain(&GC_GROUPS)
                .position(|&g| g == short)
                .unwrap() as u8
        };
        table(out, "general_category_names", &names(&gc_ordered));
        table(
            out,
            "gc_values",
            &value_lookup(&u.gcs, |i| gc_number(&u.gcs[i][0]), |i| u.gcs[i][0] != "Cs"),
        );
        let masks: Vec<u8> = (GC.iter().chain(&GC_GROUPS))
            .flat_map(|g| {
                match GC.iter().position(|x| x == g) {
                    Some(i) => 1u32 << i,
                    None => Ucd::gc_group(g),
                }
                .to_le_bytes()
            })
            .collect();
        table(out, "gc_masks", &masks);

        let in_part = |v: &[u16], i: usize| v.iter().any(|&x| x as usize == i);
        let sc_listed: Vec<bool> = (0..u.scripts.len()).map(|i| in_part(&u.sc, i)).collect();
        let unknown = value_number(&u.scripts, "Unknown") as usize;
        let scx_listed: Vec<bool> = (0..u.scripts.len())
            .map(|i| i != unknown && u.scx.iter().any(|s| s.contains(&(i as u8))))
            .collect();
        table(out, "script_names", &names(&u.scripts));
        table(
            out,
            "script_values",
            &value_lookup(&u.scripts, |i| i as u8, |i| i != unknown && sc_listed[i]),
        );
        // Script_Extensions has a table for each script some code point's extensions hold.
        let scx_flags: Vec<u8> = scx_listed.iter().map(|&b| u8::from(b)).collect();
        table(out, "scx_listed", &scx_flags);
        let age_vals = value_aliases("age");
        table(
            out,
            "age_values",
            &value_lookup(
                &age_vals,
                |i| {
                    let a = &age_vals[i][0];
                    match a.split_once('.') {
                        Some((x, y)) => {
                            let v = (x.parse().unwrap(), y.parse().unwrap());
                            1 + u.ages.iter().position(|&a| a == v).unwrap() as u8
                        }
                        None => 0,
                    }
                },
                |i| age_vals[i][0] != "NA",
            ),
        );
        for (name, vals, part) in [
            ("gcb", &u.gcbs, &u.gcb),
            ("wb", &u.wbs, &u.wb),
            ("sb", &u.sbs, &u.sb),
        ] {
            let other = value_number(vals, "Other") as usize;
            table(
                out,
                &format!("{name}_values"),
                &value_lookup(vals, |i| i as u8, |i| i != other && in_part(part, i)),
            );
        }
        table(out, "grapheme_cluster_break_names", &names(&u.gcbs));
        table(out, "word_break_names", &names(&u.wbs));
        table(out, "sentence_break_names", &names(&u.sbs));
    })
}

// ---------------------------------------------------------------------------------------------
// std::width's data: unicode-width 0.2.3's scripts/unicode.py

/// unicode.py's `WidthState`, the states std::width's tables name: a code point's width alone
/// and what it hands the character before it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum St {
    Zero,
    Narrow,
    Wide,
    Three,
    LineFeed,
    EmojiModifier,
    RegionalIndicator,
    EmojiPresentation,
    Vs123,
    Vs15,
    Vs16,
    JoiningGroupAlef,
    CombiningLongSolidusOverlay,
    HebrewLetterLamed,
    BugineseLetterYa,
    TifinaghConsonant,
    LisuToneLetterMyaNaJeu,
    OldTurkicLetterOrkhonI,
    KhmerCoengEligibleLetter,
    KiratRaiVowelSignE,
    KiratRaiVowelSignAi,
}

impl St {
    /// unicode.py's `width_alone`.
    pub fn alone(self) -> usize {
        match self {
            St::Zero | St::CombiningLongSolidusOverlay | St::Vs15 | St::Vs16 | St::Vs123 => 0,
            St::Wide | St::EmojiModifier | St::EmojiPresentation => 2,
            St::Three => 3,
            _ => 1,
        }
    }

    /// unicode.py's `table_width`: 3 marks a state std::width's `lookup` matches on.
    fn in_table(self) -> u8 {
        match self {
            St::Zero => 0,
            St::Narrow => 1,
            St::Wide => 2,
            _ => 3,
        }
    }
}

/// What std::width's `special` answers for a code point its table marks 3, as written there
/// (unicode-width's generated `lookup_width` and `lookup_width_cjk`): the generator checks it
/// against the rules for each such code point.
fn special(u: u32, cjk: bool) -> St {
    match u {
        0x0A => St::LineFeed,
        0x338 if cjk => St::CombiningLongSolidusOverlay,
        0x5DC => St::HebrewLetterLamed,
        0x622..=0x882 => St::JoiningGroupAlef,
        0x1780..=0x17AF => St::KhmerCoengEligibleLetter,
        0x17D8 => St::Three,
        0x1A10 => St::BugineseLetterYa,
        0x2D31..=0x2D6F => St::TifinaghConsonant,
        0xA4FC..=0xA4FD => St::LisuToneLetterMyaNaJeu,
        0xFE00..=0xFE02 if cjk => St::Vs123,
        0xFE01 if !cjk => St::Vs123,
        0xFE0E if !cjk => St::Vs15,
        0xFE0F => St::Vs16,
        0x10C03 => St::OldTurkicLetterOrkhonI,
        0x16D67 => St::KiratRaiVowelSignE,
        0x16D68 => St::KiratRaiVowelSignAi,
        0x1F1E6..=0x1F1FF => St::RegionalIndicator,
        0x1F3FB..=0x1F3FF => St::EmojiModifier,
        _ => St::EmojiPresentation,
    }
}

/// std::width's data.
pub struct Widths {
    /// The state of each code point outside and inside an East Asian context.
    pub not_ea: Vec<St>,
    pub ea: Vec<St>,
    pub non_transparent_zero: BTreeSet<u32>,
    pub solidus_transparent: BTreeSet<u32>,
    pub emoji_presentation: BTreeSet<u32>,
    pub text_presentation: BTreeSet<u32>,
    pub emoji_modifier_base: BTreeSet<u32>,
}

#[derive(Clone, Copy, PartialEq)]
enum Eaw {
    Narrow,
    Wide,
    Ambiguous,
}

/// The code points `file` lists with a value `keep` accepts.
fn members(file: &str, keep: impl Fn(&str) -> bool) -> BTreeSet<u32> {
    (data(file).into_iter())
        .filter(|f| keep(&f[1]))
        .flat_map(|f| cps(&f[0]))
        .collect()
}

/// UnicodeData.txt's canonical decompositions (fields cut to code point, ccc, decomposition;
/// its lines have no header).
fn decompositions() -> Vec<(u32, Vec<u32>)> {
    (text("UnicodeData.txt").lines())
        .filter_map(|l| {
            let f: Vec<&str> = l.split(';').collect();
            let d = f.get(2)?;
            if d.is_empty() || d.starts_with('<') {
                return None;
            }
            Some((hex(f[0]), d.split(' ').map(hex).collect()))
        })
        .collect()
}

impl Widths {
    fn load() -> Widths {
        // load_east_asian_widths
        let mut eaw = vec![Eaw::Narrow; N as usize];
        for f in data("EastAsianWidth.txt") {
            let w = match f[1].as_str() {
                "W" | "F" => Eaw::Wide,
                "A" => Eaw::Ambiguous,
                _ => Eaw::Narrow,
            };
            for u in cps(&f[0]) {
                eaw[u as usize] = w;
            }
        }
        for u in members("LineBreak.txt", |v| v == "AI") {
            eaw[u as usize] = Eaw::Ambiguous;
        }
        let letters = members("DerivedGeneralCategory.txt", |v| {
            matches!(v, "Lu" | "Ll" | "Lt" | "Lm" | "Lo" | "Sk")
        });
        for u in letters {
            if eaw[u as usize] == Eaw::Ambiguous {
                eaw[u as usize] = Eaw::Narrow;
            }
        }
        eaw[0x387] = Eaw::Ambiguous;
        let decomp = decompositions();
        for (c, d) in &decomp {
            if d.len() == 2 && d[1] == 0x338 && eaw[d[0] as usize] == Eaw::Ambiguous {
                eaw[*c as usize] = Eaw::Ambiguous;
            }
        }

        // load_zero_widths
        let mut zw = vec![false; N as usize];
        let dcp = listed("DerivedCoreProperties.txt");
        for name in ["Default_Ignorable_Code_Point", "Grapheme_Extend"] {
            for &u in &dcp[name] {
                zw[u as usize] = true;
            }
        }
        zw[0xFF9E] = false;
        zw[0xFF9F] = false;
        for u in members("HangulSyllableType.txt", |v| v == "V" || v == "T") {
            zw[u as usize] = true;
        }
        for u in [0x070F, 0x0605, 0x0890, 0x0891, 0x08E2] {
            zw[u] = true;
        }
        let pcm = &listed("PropList.txt")["Prepended_Concatenation_Mark"];
        for u in members("GraphemeBreakProperty.txt", |v| v == "Prepend") {
            if !pcm.contains(&u) {
                zw[u as usize] = true;
            }
        }
        zw[0x115F] = false;
        zw[0x2D7F] = false;
        zw[0xA8FA] = true;

        // load_width_maps
        let mut not_ea = Vec::with_capacity(N as usize);
        let mut ea = Vec::with_capacity(N as usize);
        for u in 0..N as usize {
            if zw[u] {
                not_ea.push(St::Zero);
                ea.push(St::Zero);
            } else {
                not_ea.push(if eaw[u] == Eaw::Wide {
                    St::Wide
                } else {
                    St::Narrow
                });
                ea.push(if eaw[u] == Eaw::Narrow {
                    St::Narrow
                } else {
                    St::Wide
                });
            }
        }
        let alef = members("DerivedJoiningGroup.txt", |v| v == "Alef");
        let emoji = listed("emoji-data.txt");
        let khmer = (0x1780..0x1783)
            .chain(0x1784..0x1788)
            .chain(0x1789..0x178D)
            .chain(0x178E..0x1794)
            .chain(0x1795..0x1799)
            .chain(0x179B..0x179E)
            .chain([0x17A0, 0x17A2, 0x17A7, 0x17AB, 0x17AC, 0x17AF]);
        let sets: Vec<(Vec<u32>, St)> = vec![
            (vec![0x0A], St::LineFeed),
            (vec![0x05DC], St::HebrewLetterLamed),
            (alef.into_iter().collect(), St::JoiningGroupAlef),
            (khmer.collect(), St::KhmerCoengEligibleLetter),
            (vec![0x17A4], St::Wide),
            (vec![0x17D8], St::Three),
            (vec![0x1A10], St::BugineseLetterYa),
            (
                (0x2D31..0x2D66).chain([0x2D6F]).collect(),
                St::TifinaghConsonant,
            ),
            (vec![0xA4FC, 0xA4FD], St::LisuToneLetterMyaNaJeu),
            (vec![0xFE0F], St::Vs16),
            (vec![0x10C03], St::OldTurkicLetterOrkhonI),
            (vec![0x16D67], St::KiratRaiVowelSignE),
            (vec![0x16D68], St::KiratRaiVowelSignAi),
            (
                emoji["Emoji_Presentation"].iter().copied().collect(),
                St::EmojiPresentation,
            ),
            (
                emoji["Emoji_Modifier"].iter().copied().collect(),
                St::EmojiModifier,
            ),
            (
                listed("PropList.txt")["Regional_Indicator"]
                    .iter()
                    .copied()
                    .collect(),
                St::RegionalIndicator,
            ),
        ];
        for (us, st) in sets {
            for u in us {
                not_ea[u as usize] = st;
                ea[u as usize] = st;
            }
        }
        ea[0x338] = St::CombiningLongSolidusOverlay;
        ea[0xFE00] = St::Vs123;
        ea[0xFE02] = St::Vs123;
        not_ea[0xFE01] = St::Vs123;
        not_ea[0xFE0E] = St::Vs15;

        // load_non_transparent_zero_widths, over the non-East-Asian map as unicode.py's main.
        let transparent = members("DerivedJoiningType.txt", |v| v == "T");
        let non_transparent_zero = (0..N)
            .filter(|&u| not_ea[u as usize].alone() == 0 && !transparent.contains(&u))
            .collect();

        // load_ligature_transparent, then load_solidus_transparent (all of it: std::width's
        // `is_solidus_transparent` tests `is_ligature_transparent` first all the same).
        let marks = members("DerivedGeneralCategory.txt", |v| {
            matches!(v, "Mn" | "Mc" | "Me")
        });
        let mut ligature: BTreeSet<u32> = dcp["Default_Ignorable_Code_Point"]
            .intersection(&marks)
            .copied()
            .collect();
        ligature.insert(0x200D);
        let ccc: HashMap<u32, u32> = (text("UnicodeData.txt").lines())
            .map(|l| {
                let f: Vec<&str> = l.split(';').collect();
                (hex(f[0]), f[1].parse().unwrap())
            })
            .collect();
        let mut solidus: BTreeSet<u32> = (ccc.iter())
            .filter(|&(_, &c)| c > 1)
            .map(|(&u, _)| u)
            .chain(ligature.iter().copied())
            .collect();
        loop {
            let n = solidus.len();
            for (c, d) in &decomp {
                if d.iter().all(|x| solidus.contains(x)) {
                    solidus.insert(*c);
                }
            }
            if solidus.len() == n {
                break;
            }
        }

        // load_emoji_presentation_sequences, load_text_presentation_sequences
        let mut emoji_presentation = BTreeSet::new();
        let mut text_seq = BTreeSet::new();
        for f in data("emoji-variation-sequences.txt") {
            let (base, vs) = f[0].split_once(' ').expect("a variation sequence");
            match (vs.trim(), f[1].as_str()) {
                ("FE0F", "emoji style") => emoji_presentation.insert(hex(base)),
                ("FE0E", "text style") => text_seq.insert(hex(base)),
                _ => false,
            };
        }
        let text_presentation = (text_seq.intersection(&emoji["Emoji_Presentation"]))
            .copied()
            .filter(|u| !(0x1F200..0x1F300).contains(u))
            .collect();

        // The match std::width writes for the states its table marks 3.
        for (cjk, map) in [(false, &not_ea), (true, &ea)] {
            for (u, &st) in map.iter().enumerate() {
                if st.in_table() == 3 {
                    assert_eq!(special(u as u32, cjk), st, "U+{u:04X} (East Asian: {cjk})");
                }
            }
        }
        let lam: BTreeSet<u32> = members("DerivedJoiningGroup.txt", |v| v == "Lam");
        let want_lam: BTreeSet<u32> = [0x644, 0x76A, 0x8A6, 0x8C7]
            .into_iter()
            .chain(0x6B5..=0x6B8)
            .collect();
        assert_eq!(
            lam, want_lam,
            "Joining_Group=Lam changed: update std::width's is_lam"
        );
        let want_ligature: BTreeSet<u32> = [0x34F, 0x180F, 0x200D]
            .into_iter()
            .chain(0x17B4..=0x17B5)
            .chain(0x180B..=0x180D)
            .chain(0xFE00..=0xFE0F)
            .chain(0xE0100..=0xE01EF)
            .collect();
        assert_eq!(
            ligature, want_ligature,
            "update std::width's is_ligature_transparent"
        );

        Widths {
            not_ea,
            ea,
            non_transparent_zero,
            solidus_transparent: solidus,
            emoji_presentation,
            text_presentation,
            emoji_modifier_base: emoji["Emoji_Modifier_Base"].clone(),
        }
    }

    /// unicode-width's `single_char_width` (and `_cjk`).
    pub fn char_width(&self, u: u32, cjk: bool) -> Option<usize> {
        match u {
            0x20..=0x7E => Some(1),
            0..=0x9F => None,
            _ => Some((if cjk { &self.ea } else { &self.not_ea })[u as usize].alone()),
        }
    }
}

pub fn widths() -> &'static Widths {
    static W: LazyLock<Widths> = LazyLock::new(Widths::load);
    &W
}

/// The three-level width table (std::width's `lookup`): `root[u >> 13]` numbers a 64-byte row of
/// `middle`, whose byte `(u >> 7) & 63` numbers a 32-byte row of `leaves`, holding the 2-bit
/// width of `u` at bits `2 * (u & 3)` of byte `(u >> 2) & 31`. Both roots share the rows.
fn width_tables(w: &Widths) -> [Vec<u8>; 4] {
    let mut leaves: Vec<[u8; 32]> = Vec::new();
    let mut middle: Vec<[u8; 64]> = Vec::new();
    let mut roots = [Vec::new(), Vec::new()];
    for (k, map) in [&w.not_ea, &w.ea].into_iter().enumerate() {
        for top in 0..(N >> 13) {
            let mut row = [0u8; 64];
            for (m, slot) in row.iter_mut().enumerate() {
                let mut leaf = [0u8; 32];
                for i in 0..128u32 {
                    let u = top << 13 | (m as u32) << 7 | i;
                    leaf[(i >> 2) as usize] |= map[u as usize].in_table() << (2 * (i & 3));
                }
                let j = leaves.iter().position(|l| *l == leaf).unwrap_or_else(|| {
                    leaves.push(leaf);
                    leaves.len() - 1
                });
                *slot = u8::try_from(j).expect("at most 256 leaves");
            }
            let j = middle.iter().position(|r| *r == row).unwrap_or_else(|| {
                middle.push(row);
                middle.len() - 1
            });
            roots[k].push(u8::try_from(j).expect("at most 256 rows"));
        }
    }
    let [root, root_cjk] = roots;
    [root, root_cjk, middle.concat(), leaves.concat()]
}

/// `src`, std/width.weir as committed, with its header line and tables rewritten.
pub fn width_module(src: &str) -> String {
    let w = widths();
    generated(src, |out| {
        let [root, root_cjk, middle, leaves] = width_tables(w);
        table(out, "width_root", &root);
        table(out, "width_root_cjk", &root_cjk);
        table(out, "width_middle", &middle);
        table(out, "width_leaves", &leaves);
        let r = |s: &BTreeSet<u32>| range_bytes(&ranges(s.iter().copied()));
        table(
            out,
            "non_transparent_zero_widths",
            &r(&w.non_transparent_zero),
        );
        table(out, "solidus_transparent", &r(&w.solidus_transparent));
        table(out, "emoji_presentation", &r(&w.emoji_presentation));
        table(out, "text_presentation", &r(&w.text_presentation));
        table(out, "emoji_modifier_base", &r(&w.emoji_modifier_base));
    })
}

// ---------------------------------------------------------------------------------------------
// The probing programs

const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;

fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(FNV_PRIME)
}

/// The probes' `name`: `s`'s length and bytes mixed in.
fn name(h: u64, s: &str) -> u64 {
    s.bytes()
        .fold(mix(h, s.len() as u64), |h, b| mix(h, u64::from(b)))
}

/// The questions tests/std/ucd_tables.weir asks of a character; 16 and above is binary
/// property `q - 16`.
const UCD_QUESTIONS: u32 = 11;

/// tests/std/ucd_tables.weir's `answer`.
pub fn ucd_answer(h: u64, u: u32, q: u32) -> u64 {
    let d = ucd();
    let i = u as usize;
    match q {
        0 => name(h, GC[d.gc[i] as usize]),
        1 => name(h, &d.scripts[d.sc[i] as usize][0]),
        2 => (d.scx[i].iter()).fold(h, |h, &s| name(h, &d.scripts[s as usize][0])),
        3 => match d.age[i] {
            0 => mix(h, 255),
            a => {
                let (x, y) = d.ages[a as usize - 1];
                mix(mix(h, u64::from(x)), u64::from(y))
            }
        },
        4 => name(h, &d.gcbs[d.gcb[i] as usize][0]),
        5 => name(h, &d.wbs[d.wb[i] as usize][0]),
        6 => name(h, &d.sbs[d.sb[i] as usize][0]),
        7 => mix(h, u64::from(*d.fold.get(&u).unwrap_or(&u))),
        8 => {
            let mut orbit = vec![u];
            while let Some(&x) = d.orbit_next.get(orbit.last().unwrap()).filter(|&&x| x != u) {
                orbit.push(x);
            }
            orbit.sort_unstable();
            (orbit.into_iter())
                .filter(|&x| x != u)
                .fold(h, |h, x| mix(h, u64::from(x)))
        }
        9 => mix(h, u64::from(d.word.contains(&u))),
        10 => {
            let next = d.orbit_next.range(u..).next().map_or(N, |(&x, _)| x);
            mix(h, u64::from(next))
        }
        _ => mix(h, u64::from(d.bools[(q - 16) as usize].1.contains(&u))),
    }
}

/// The class names tests/std/ucd_tables.weir's `classes` resolves, as `class` or `class_by_value`
/// takes them: every value of every property std::ucd resolves, and the special names.
pub fn class_queries() -> Vec<(Option<String>, String)> {
    let d = ucd();
    let mut q: Vec<(Option<String>, String)> = Vec::new();
    for s in ["Any", "Assigned", "ASCII"] {
        q.push((None, s.to_string()));
    }
    for (n, _) in &d.bools {
        q.push((None, n.clone()));
    }
    for a in &d.gcs {
        q.push((Some("gc".into()), a[1].clone()));
    }
    for a in &d.scripts {
        q.push((Some("sc".into()), a[1].clone()));
        q.push((Some("scx".into()), a[1].clone()));
    }
    for a in value_aliases("age") {
        q.push((Some("age".into()), a[0].clone()));
    }
    for (p, vals) in [("gcb", &d.gcbs), ("wb", &d.wbs), ("sb", &d.sbs)] {
        for a in vals {
            q.push((Some(p.into()), a[1].clone()));
        }
    }
    q
}

/// The ranges regex-syntax's class for `query` holds, or the error it gives (1 for
/// PropertyNotFound, 2 for PropertyValueNotFound), from the data rather than std::ucd's tables.
pub fn class_ranges(prop: Option<&str>, value: &str) -> Result<Vec<(u32, u32)>, u64> {
    let d = ucd();
    let by =
        |v: &[u16], keep: &dyn Fn(u16) -> bool| ranges((0..N).filter(|&u| keep(v[u as usize])));
    let gc_class = |short: &str| -> Result<Vec<(u32, u32)>, u64> {
        match short {
            "Cs" => Err(2),
            _ => {
                let m = match GC.iter().position(|&g| g == short) {
                    Some(i) => 1u32 << i,
                    None => Ucd::gc_group(short),
                };
                let cs = 1 << GC.iter().position(|&g| g == "Cs").unwrap();
                if m & cs == 0 {
                    return Ok(by(&d.gc, &|g| m >> g & 1 == 1));
                }
                // A group holding Surrogate: ucd-generate's ranges run through the
                // surrogates (`('\u{D7FC}', '\u{F8FF}')`), never starting or ending in them.
                let mut out: Vec<(u32, u32)> = Vec::new();
                for u in (0..N).filter(|&u| m >> d.gc[u as usize] & 1 == 1) {
                    match out.last_mut() {
                        Some((_, hi)) if *hi + 1 == u => *hi = u,
                        _ => out.push((u, u)),
                    }
                }
                let s = 0xD800..=0xDFFF;
                out.retain(|(a, b)| !(s.contains(a) && s.contains(b)));
                for (a, b) in &out {
                    assert!(
                        !s.contains(a) && !s.contains(b),
                        "a range ends in a surrogate"
                    );
                }
                Ok(out)
            }
        }
    };
    let script_number = |long: &str| d.scripts.iter().position(|a| a[1] == long).unwrap();
    match prop {
        None => match value {
            "Any" => Ok(vec![(0, 0x10FFFF)]),
            "ASCII" => Ok(vec![(0, 0x7F)]),
            "Assigned" => Ok(by(&d.gc, &|g| GC[g as usize] != "Cn")),
            _ => Ok(ranges(
                d.bools
                    .iter()
                    .find(|(n, _)| n == value)
                    .unwrap()
                    .1
                    .iter()
                    .copied(),
            )),
        },
        Some("gc") => {
            let short = d.gcs.iter().find(|a| a[1] == value).unwrap()[0].clone();
            gc_class(&short)
        }
        Some("sc") => match by(&d.sc, &|s| s as usize == script_number(value)) {
            r if r.is_empty() || value == "Unknown" => Err(2),
            r => Ok(r),
        },
        Some("scx") => {
            let s = script_number(value) as u8;
            match ranges((0..N).filter(|&u| d.scx[u as usize].contains(&s))) {
                r if r.is_empty() || value == "Unknown" => Err(2),
                r => Ok(r),
            }
        }
        Some("age") => match value.split_once('.') {
            None => Err(2),
            Some((x, y)) => {
                let v: (u8, u8) = (x.parse().unwrap(), y.parse().unwrap());
                let k = 1 + d.ages.iter().position(|&a| a == v).unwrap() as u16;
                Ok(by(&d.age, &|a| a != 0 && a <= k))
            }
        },
        Some(p) => {
            let (vals, part) = match p {
                "gcb" => (&d.gcbs, &d.gcb),
                "wb" => (&d.wbs, &d.wb),
                _ => (&d.sbs, &d.sb),
            };
            let i = value_number(vals, value);
            match by(part, &|x| x == i) {
                r if r.is_empty() || value == "Other" => Err(2),
                r => Ok(r),
            }
        }
    }
}

/// What tests/std/ucd_tables.weir's `classes` answers: each class query's ranges or error.
fn ucd_classes() -> u64 {
    (class_queries().iter()).fold(FNV_OFFSET, |h, (p, v)| {
        match class_ranges(p.as_deref(), v) {
            Err(e) => mix(h, e),
            Ok(r) => (r.iter()).fold(mix(h, 0), |h, &(a, b)| {
                mix(mix(h, u64::from(a)), u64::from(b))
            }),
        }
    })
}

/// What tests/std/ucd_tables.weir's `every` answers: every question but the binary properties
/// about every scalar value, then each binary property of every scalar value, then `classes`.
#[allow(dead_code)] // tests/native.rs reads it, tests/unicode.rs does not
pub fn ucd_every() -> u64 {
    let scalars = || (0..N).filter(|u| !(0xD800..=0xDFFF).contains(u));
    let h = scalars().fold(FNV_OFFSET, |h, u| {
        (0..UCD_QUESTIONS).fold(mix(h, u64::from(u)), |h, q| ucd_answer(h, u, q))
    });
    let h = (16..16 + ucd().bools.len() as u32)
        .fold(h, |h, q| scalars().fold(h, |h, u| ucd_answer(h, u, q)));
    mix(h, ucd_classes())
}

/// How many edges of each question's data the probes take, evenly spaced: each table's lookup
/// is the same code, so a sample checks it in the interpreter, and tests/native.rs checks every
/// scalar value.
const UCD_EDGES: usize = 20;

/// The probes of each question: the values on either side of a sample of the edges of the
/// data it reads, its first and last included.
fn ucd_probes() -> Vec<(u32, u32)> {
    let d = ucd();
    let mut out: Vec<(u32, BTreeSet<u32>)> = Vec::new();
    let edges = |key: &dyn Fn(u32) -> u64| {
        let all: Vec<u32> = (1..N).filter(|&u| key(u) != key(u - 1)).collect();
        let n = all.len();
        let take = UCD_EDGES.min(n);
        (0..take)
            .map(|i| {
                all[if take > 1 {
                    i * (n - 1) / (take - 1)
                } else {
                    0
                }]
            })
            .flat_map(|u| [u - 1, u])
            .collect::<BTreeSet<u32>>()
    };
    let parts: [&Vec<u16>; 6] = [&d.gc, &d.sc, &d.age, &d.gcb, &d.wb, &d.sb];
    for (q, v) in [(0, 0), (1, 1), (3, 2), (4, 3), (5, 4), (6, 5)] {
        out.push((q, edges(&|u| u64::from(parts[v][u as usize]))));
    }
    out.push((
        2,
        edges(&|u| {
            d.scx[u as usize]
                .iter()
                .fold(0, |h, &s| mix(h, u64::from(s)))
        }),
    ));
    let fold_edges = |m: &BTreeMap<u32, u32>| {
        edges(&|u| u64::from(m.get(&u).map_or(0, |&t| t.wrapping_sub(u) & 0xFF_FFFF) + 1))
    };
    out.push((7, fold_edges(&d.fold)));
    out.push((8, fold_edges(&d.orbit_next)));
    out.push((10, fold_edges(&d.orbit_next)));
    out.push((9, edges(&|u| u64::from(d.word.contains(&u)))));
    for (i, (_, set)) in d.bools.iter().enumerate() {
        out.push((16 + i as u32, edges(&|u| u64::from(set.contains(&u)))));
    }
    let ends = [0, 0x7F, 0x80, 0xD7FF, 0xE000, 0x10FFFF];
    (out.into_iter())
        .flat_map(|(q, mut set)| {
            set.extend(ends);
            set.into_iter()
                .filter(|u| !(0xD800..=0xDFFF).contains(u))
                .map(move |u| (u, q))
        })
        .collect()
}

/// tests/std/ucd_tables.weir's `run` over `probes`.
fn ucd_run(probes: &[(u32, u32)]) -> u64 {
    (probes.iter()).fold(FNV_OFFSET, |h, &(u, q)| {
        ucd_answer(mix(h, u64::from(u) | u64::from(q) << 24), u, q)
    })
}

const UCD_PROGRAM: &str = r#"// std::ucd against the UCD files at a sample of the edges of its tables ±1, generated with
// std/ucd.weir by `just unicode --write`, which computes the values below from
// tests/unicode/ucd/. `main` and each `#[test]` take a slice of the probes, one run's fuel
// each; tests/native.rs runs `every`, every question about every scalar value and every class
// regex-syntax resolves, natively as `main`.
use std::test::{assert_eq};
use std::ucd::{BinaryProperty, Class, ClassError, age, class, class_by_value, fold_orbit, general_category, grapheme_cluster_break, is_word_char, next_folded, script, script_extensions, sentence_break, simple_fold, word_break};

// FNV-1a's step.
fn mix(h: u64, x: u64) -> u64 {
    (h ^ x) *% 1099511628211
}

// `h` with the length and bytes of `s` mixed in.
fn name(h: u64, s: &[u8]) -> u64 {
    let h = mix(h, u64::from(s.len()));
    for i in 0..s.len() { h = mix(h, u64::from(s[i])) };
    h
}

fn flag(b: Bool) -> u64 {
    if b { 1 } else { 0 }
}

// `h` with `c`'s answer to question `q` mixed in; `p` is binary property `q - 16`.
fn answer(h: u64, c: char, q: u32, p: Option<BinaryProperty>) -> u64 {
    match q {
        0 => name(h, general_category(c).short_name()),
        1 => name(h, script(c).short_name()),
        2 => {
            for s in script_extensions(c) { h = name(h, s.short_name()) };
            h
        },
        3 => match age(c) {
            Some((a, b)) => mix(mix(h, u64::from(a)), u64::from(b)),
            None => mix(h, 255),
        },
        4 => name(h, grapheme_cluster_break(c).short_name()),
        5 => name(h, word_break(c).short_name()),
        6 => name(h, sentence_break(c).short_name()),
        7 => mix(h, u64::from(u32::from(simple_fold(c)))),
        8 => {
            for x in fold_orbit(c) { h = mix(h, u64::from(u32::from(x))) };
            h
        },
        9 => mix(h, flag(is_word_char(c))),
        10 => match next_folded(c) {
            Some(x) => mix(h, u64::from(u32::from(x))),
            None => mix(h, 1114112),
        },
        _ => match p {
            Some(b) => mix(h, flag(b.contains(c))),
            None => mix(h, 7),
        },
    }
}

// `h` with the class `r` resolved to mixed in: its ranges, or its error.
fn ranges(h: u64, r: Result<Class, ClassError>) -> u64 {
    match r {
        Ok(k) => {
            h = mix(h, 0);
            for (a, b) in k.ranges() {
                h = mix(mix(h, u64::from(u32::from(a))), u64::from(u32::from(b)))
            };
            h
        },
        Err(ClassError::PropertyNotFound) => mix(h, 1),
        Err(ClassError::PropertyValueNotFound) => mix(h, 2),
    }
}

// Every scalar value's every answer but the binary properties, then each binary property's,
// then every class.
fn every() -> u64 {
    let h: u64 = 14695981039346656037;
    for u in 0u32..1114112 {
        let Some(c) = char::from_u32(u) else { continue };
        h = mix(h, u64::from(u));
        for q in 0u32..11 { h = answer(h, c, q, None) };
    };
    for q in 16u32..16 +% BINARY_COUNT {
        let p = BinaryProperty::from_name(binary_name(q -% 16));
        for u in 0u32..1114112 {
            let Some(c) = char::from_u32(u) else { continue };
            h = answer(h, c, q, p);
        };
    };
    mix(h, classes())
}

// Probes `from` to `to`: little-endian `u32`s, a scalar value with its question above it,
// sorted by question, so a binary property's name is resolved once.
fn run(from: usize, to: usize) -> u64 {
    let t = probes();
    let n = t.len();
    if n < 4 { return 0 };
    let last = n - 4;
    let h: u64 = 14695981039346656037;
    let q0: u32 = 0;
    let p: Option<BinaryProperty> = None;
    for i in from..to {
        let k = i *% 4;
        if k > last { return 0 };
        let r = load_le::<u32>(t, k);
        let Some(c) = char::from_u32(r & 16777215) else { return 0 };
        let q = r >> 24;
        if q >= 16 && q != q0 {
            p = BinaryProperty::from_name(binary_name(q -% 16));
            q0 = q;
        };
        h = answer(mix(h, u64::from(r)), c, q, p);
    };
    h
}
"#;

/// What `answer` weighs, in lookups' worth of fuel (about 1500 interpreter steps each).
fn ucd_weight(q: u32) -> usize {
    match q {
        2 | 8 => 2,
        _ => 1,
    }
}

/// The weight of the probes one run takes: `main` and each `#[test]` stay within the suite's
/// million steps with room to spare.
const UCD_BUDGET: usize = 400;

/// tests/std/ucd_tables.weir.
pub fn ucd_program() -> String {
    let d = ucd();
    let probes = ucd_probes();
    let mut slices = vec![0];
    let mut weight = 0;
    for (i, &(_, q)) in probes.iter().enumerate() {
        weight += ucd_weight(q);
        if weight > UCD_BUDGET {
            slices.push(i);
            weight = ucd_weight(q);
        }
    }
    slices.push(probes.len());
    let mut out = UCD_PROGRAM.replace("16 +% BINARY_COUNT", &(16 + d.bools.len()).to_string());
    writeln!(
        out,
        "\n// Binary property `i`'s name.\nfn binary_name(i: u32) -> &[u8] {{\n    match i {{"
    )
    .unwrap();
    for (i, (n, _)) in d.bools.iter().enumerate() {
        writeln!(out, "        {i} => b\"{n}\",").unwrap();
    }
    writeln!(out, "        _ => b\"\",\n    }}\n}}").unwrap();
    writeln!(
        out,
        "\n// Every class regex-syntax resolves, mixed in turn.\nfn classes() -> u64 {{"
    )
    .unwrap();
    writeln!(out, "    let h: u64 = 14695981039346656037;").unwrap();
    for (p, v) in class_queries() {
        match p {
            None => writeln!(out, "    h = ranges(h, class(b\"{v}\"));").unwrap(),
            Some(p) => writeln!(
                out,
                "    h = ranges(h, class_by_value(b\"{p}\", b\"{v}\"));"
            )
            .unwrap(),
        }
    }
    writeln!(out, "    h\n}}").unwrap();
    let main = ucd_run(&probes[..slices[1]]);
    writeln!(out, "\nfn main() -> u64 {{\n    run(0, {})\n}}", slices[1]).unwrap();
    for (n, w) in slices.windows(2).enumerate().skip(1) {
        let h = ucd_run(&probes[w[0]..w[1]]);
        let (a, b) = (w[0], w[1]);
        writeln!(
            out,
            "\n#[test]\nfn edges_{n}() with Panic, Alloc {{\n    assert_eq(run({a}, {b}), {h})\n}}"
        )
        .unwrap();
    }
    let bytes: Vec<u8> = (probes.iter())
        .flat_map(|&(u, q)| (u | q << 24).to_le_bytes())
        .collect();
    table(&mut out, "probes", &bytes);
    writeln!(out, "\n//> outcome: value {main}\n//> trace:").unwrap();
    super::tables::unread(&mut out, &[59, 75, 189]);
    out
}

/// tests/std/width_tables.weir's `answer`: question 0 `char_width`, 1 `char_width_cjk`.
fn width_answer(h: u64, u: u32, q: u32) -> u64 {
    match widths().char_width(u, q == 1) {
        Some(w) => mix(h, w as u64),
        None => mix(h, 255),
    }
}

/// What tests/std/width_tables.weir's `every` answers.
#[allow(dead_code)] // tests/native.rs reads it, tests/unicode.rs does not
pub fn width_every() -> u64 {
    (0..N)
        .filter(|u| !(0xD800..=0xDFFF).contains(u))
        .fold(FNV_OFFSET, |h, u| {
            (0..2).fold(mix(h, u64::from(u)), |h, q| width_answer(h, u, q))
        })
}

fn width_probes() -> Vec<(u32, u32)> {
    let w = widths();
    let mut out = Vec::new();
    for q in 0..2u32 {
        let mut set = BTreeSet::from([
            0, 0x1F, 0x20, 0x7E, 0x7F, 0x9F, 0xA0, 0xD7FF, 0xE000, 0x10FFFF,
        ]);
        for u in 1..N {
            if w.char_width(u, q == 1) != w.char_width(u - 1, q == 1) {
                set.extend([u - 1, u]);
            }
        }
        out.extend(
            set.into_iter()
                .filter(|u| !(0xD800..=0xDFFF).contains(u))
                .map(|u| (u, q)),
        );
    }
    out
}

fn width_run(probes: &[(u32, u32)]) -> u64 {
    (probes.iter()).fold(FNV_OFFSET, |h, &(u, q)| {
        width_answer(mix(h, u64::from(u) | u64::from(q) << 24), u, q)
    })
}

const WIDTH_PROGRAM: &str = r#"// std::width against the UCD files at every edge of its tables ±1, generated with
// std/width.weir by `just unicode --write`, which computes the values below
// from tests/unicode/ucd/ by unicode-width 0.2.3's rules. `main` and each `#[test]` take a slice
// of the probes, one run's fuel each; tests/native.rs runs `every`, both widths of every scalar
// value, natively as `main`.
use std::width::{char_width, char_width_cjk};

// FNV-1a's step.
fn mix(h: u64, x: u64) -> u64 {
    (h ^ x) *% 1099511628211
}

// `h` with `c`'s width (question 0) or East Asian width (1) mixed in, 255 for none.
fn answer(h: u64, c: char, q: u32) -> u64 {
    let w = if q == 0 { char_width(c) } else { char_width_cjk(c) };
    match w {
        Some(n) => mix(h, u64::from(n)),
        None => mix(h, 255),
    }
}

// Both widths of every scalar value.
fn every() -> u64 {
    let h: u64 = 14695981039346656037;
    for u in 0u32..1114112 {
        let Some(c) = char::from_u32(u) else { continue };
        h = mix(h, u64::from(u));
        h = answer(h, c, 0);
        h = answer(h, c, 1);
    };
    h
}

// Probes `from` to `to`: little-endian `u32`s, a scalar value with its question above it.
fn run(from: usize, to: usize) -> u64 {
    let t = probes();
    let n = t.len();
    if n < 4 { return 0 };
    let last = n - 4;
    let h: u64 = 14695981039346656037;
    for i in from..to {
        let k = i *% 4;
        if k > last { return 0 };
        let r = load_le::<u32>(t, k);
        let Some(c) = char::from_u32(r & 16777215) else { return 0 };
        h = answer(mix(h, u64::from(r)), c, r >> 24);
    };
    h
}
"#;

const WIDTH_BUDGET: usize = 4000;

/// tests/std/width_tables.weir.
pub fn width_program() -> String {
    let probes = width_probes();
    let mut out = WIDTH_PROGRAM.to_string();
    let cuts: Vec<usize> = (0..probes.len())
        .step_by(WIDTH_BUDGET)
        .chain([probes.len()])
        .collect();
    let main = width_run(&probes[..cuts[1]]);
    writeln!(out, "\nfn main() -> u64 {{\n    run(0, {})\n}}", cuts[1]).unwrap();
    for (n, w) in cuts.windows(2).enumerate().skip(1) {
        let h = width_run(&probes[w[0]..w[1]]);
        let (a, b) = (w[0], w[1]);
        writeln!(
            out,
            "\n#[test]\nfn edges_{n}() with Panic, Alloc {{\n    assert_eq(run({a}, {b}), {h})\n}}"
        )
        .unwrap();
    }
    let bytes: Vec<u8> = (probes.iter())
        .flat_map(|&(u, q)| (u | q << 24).to_le_bytes())
        .collect();
    table(&mut out, "probes", &bytes);
    writeln!(out, "\n//> outcome: value {main}\n//> trace:").unwrap();
    super::tables::unread(&mut out, &[23]);
    out
}
