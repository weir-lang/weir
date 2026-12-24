//! Native and interpreter facts of std's declared bodies. Clients read their committed
//! summaries, so only the executable's node annotations need to cross that boundary. A
//! demand load numbers items differently: index by unit and expression in the body walk.

use super::*;

const VERSION: &str = env!("WEIR_STD_VERSION");

/// A single table walk for the writer and reader. An id missing from the walk is a miss,
/// never a partly restored type, region or proof.
fn remap(facts: Literals, id: impl Fn(ExprId) -> Option<ExprId>) -> Option<Literals> {
    let Literals {
        widths,
        f32s,
        dyns,
        exprs,
        lets,
        let_tys,
        elems,
        frames,
        entailed,
    } = facts;
    macro_rules! mapped {
        ($table:ident) => {
            $table
                .into_iter()
                .map(|(k, v)| Some((id(k)?, v)))
                .collect::<Option<_>>()?
        };
    }
    Some(Literals {
        widths: mapped!(widths),
        f32s: f32s.into_iter().map(&id).collect::<Option<_>>()?,
        dyns: mapped!(dyns),
        exprs: mapped!(exprs),
        lets: mapped!(lets),
        let_tys: mapped!(let_tys),
        elems: mapped!(elems),
        frames: mapped!(frames),
        entailed: mapped!(entailed),
    })
}

fn key(unit: Unit<'_>) -> &str {
    match unit {
        Unit::Fn(n) | Unit::Extern(n) | Unit::Handler(n) | Unit::Drop(n) | Unit::Const(n) => n,
    }
}

fn nodes(bodies: &[(&[Param], &Block)]) -> Vec<ExprId> {
    let mut ids = Vec::new();
    for (_, b) in bodies {
        walk_block(b, &mut |e| ids.push(e.id));
    }
    ids
}

/// None for an edited std or a compiler built with unblessed std sources.
pub(crate) fn facts(prog: &Program) -> Option<Literals> {
    if prog.std_files.is_empty() || prog.std_files.iter().any(|f| f.embedded().is_none()) {
        return None;
    }
    read(prog, include_str!("../stdlib/checked.txt"))
}

impl Report {
    pub(crate) fn include_embedded(&mut self, mut library: Literals) {
        // A handler reached both through a declared function and directly has a live check.
        // Keep that check's results where the two overlap.
        let live = std::mem::take(&mut self.literals);
        library.widths.extend(live.widths);
        library.f32s.extend(live.f32s);
        library.dyns.extend(live.dyns);
        library.exprs.extend(live.exprs);
        library.lets.extend(live.lets);
        library.let_tys.extend(live.let_tys);
        library.elems.extend(live.elems);
        library.frames.extend(live.frames);
        library.entailed.extend(live.entailed);
        self.literals = library;
    }
}

fn read(prog: &Program, snapshot: &str) -> Option<Literals> {
    let mut lines = snapshot.lines();
    if lines.next()? != VERSION {
        return None;
    }
    let entries: HashMap<_, _> = lines.filter_map(|l| l.split_once(' ')).collect();
    let mut all = Literals::default();
    let mut library = HashSet::new();
    for item in prog.items().filter(|i| prog.library(i.span().file)) {
        if let Some(n) = item.name() {
            library.insert((item.span().item, n));
        }
    }
    for (unit, item, bodies) in unit_bodies(prog) {
        let name = key(unit);
        if !library.contains(&(item, name)) {
            continue;
        }
        let Some(&hex) = entries.get(name) else {
            continue;
        };
        let ids = nodes(&bodies);
        let (pairs, []) = hex.as_bytes().as_chunks::<2>() else {
            return None;
        };
        let bytes = pairs
            .iter()
            .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok())
            .collect::<Option<Vec<_>>>()?;
        let facts = remap(decode_facts(&bytes)?, |k| {
            ids.get(k.local as usize).copied()
        })?;
        all.extend(&facts);
    }
    Some(all)
}

#[cfg(test)]
const BUF: &str = "use std::buf::{Buf};\n\nfn main() -> Int with Alloc {\n    let b: Buf<u8> = Buf::new();\n    b.push(3u8);\n    b.push(4u8);\n    if b.len() > 1 {\n        b.swap(0, 1);\n    }\n    b.len().wrap::<Int>()\n}\n";

/// A kept check skips the embedded std's reached bodies (`Persisted::embedded`) and takes
/// their run facts from the table (`include_embedded`): the facts a check of them gives.
#[cfg(test)]
#[test]
fn a_check_skipping_std_bodies_takes_their_facts_from_the_table() {
    let opts = crate::surface::LoadOptions::default();
    let an = crate::Analysis::load("main.weir", BUF, &crate::surface::NoFiles, opts);
    let prog = an.program().expect("elaborates");
    let library = facts(prog).expect("an unedited std");
    assert_ne!(library, Literals::default());
    let live = run_facts(&report(prog, None, None).expect("uncancellable").literals);
    let persisted = Persisted {
        key: &certificate_key(prog),
        certs: None,
        embedded: true,
    };
    let (mut r, _) = report_certified(prog, None, &persisted, None).expect("uncancellable");
    assert!(r.diags.is_empty(), "{:?}", r.diags);
    assert_ne!(run_facts(&r.literals), live);
    r.include_embedded(library);
    assert_eq!(run_facts(&r.literals), live);
}

/// A std file that is not the embedded one (an edited std) reads nothing of the table.
#[cfg(test)]
#[test]
fn an_edited_std_has_no_checked_facts() {
    let opts = crate::surface::LoadOptions::default();
    let an = crate::Analysis::load("main.weir", BUF, &crate::surface::NoFiles, opts);
    let mut prog = an.into_program().expect("elaborates");
    assert!(facts(&prog).is_some());
    prog.std_files.push(FileId::User(9));
    assert_eq!(facts(&prog), None);
}

#[cfg(test)]
#[test]
fn checked_std_facts() {
    use crate::surface::{LoadOptions, NoFiles, StdLoad};
    use std::fmt::Write;
    let mut source = String::new();
    for (file, _) in crate::stdlib::FILES {
        if let Some(m) = file.strip_suffix(".weir") {
            writeln!(source, "use std::{}::{{}};", m.replace('/', "::")).unwrap();
        }
    }
    let opts = LoadOptions {
        library: true,
        std: StdLoad::Whole,
        ..Default::default()
    };
    let an = crate::Analysis::load("all.weir", &source, &NoFiles, opts);
    let prog = an.program().expect("all embedded std elaborates");
    let items = prog.items().map(|i| i.span().item).collect();
    let (driver, diags) =
        Driver::check_program_cancellable(prog, None, Some(&items), None, None, None).unwrap();
    assert!(diags.is_empty(), "{diags:?}");
    let (report, _, _) = driver.report(diags);
    let mut by_unit = HashMap::new();
    for entry in &report.memo.entries {
        by_unit.insert(&*entry.unit, &entry.literals);
    }
    let mut rows = BTreeMap::new();
    for (u, _, bodies) in unit_bodies(prog) {
        let Some(lits) = by_unit.get(&UnitName::of(u)) else {
            continue;
        };
        let facts = run_facts(lits);
        if facts == Literals::default() {
            continue;
        }
        let ids = nodes(&bodies);
        let facts = remap(facts, |k| {
            Some(ExprId {
                item: ItemId::FILE,
                local: ids.iter().position(|&i| i == k)? as u32,
            })
        })
        .expect("a node of its unit");
        let bytes = encode_facts(&facts).unwrap_or_else(|| panic!("{u:?}: {facts:?}"));
        let mut hex = String::new();
        for b in bytes {
            write!(hex, "{b:02x}").unwrap();
        }
        assert!(rows.insert(key(u), hex).is_none());
    }
    let mut expected = format!("{VERSION}\n");
    for (name, hex) in rows {
        writeln!(expected, "{name} {hex}").unwrap();
    }
    assert_eq!(read(prog, &expected), Some(run_facts(&report.literals)));
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/stdlib/checked.txt");
    let current = std::fs::read_to_string(&path).as_deref().ok() == Some(&expected);
    // Every build embeds the file: one written as it was would be built again.
    if !current && std::env::var_os("WEIR_BLESS").is_some() {
        return std::fs::write(&path, &expected).unwrap();
    }
    assert!(
        current,
        "regenerate std facts: WEIR_BLESS=1 cargo test --release --lib checked_std_facts"
    );
}
