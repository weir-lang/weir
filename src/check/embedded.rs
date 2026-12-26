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

/// What a unit's row in the table is found by, the same in every load: a closure literal's code
/// has none, as its name holds its item's number in the load (`Clo__I_N`), another closure's in
/// another.
fn key(unit: Unit<'_>) -> Option<&str> {
    let (Unit::Fn(n) | Unit::Extern(n) | Unit::Handler(n) | Unit::Drop(n) | Unit::Const(n)) = unit;
    (!n.contains(crate::syntax::CLOSURE_STRUCT)).then_some(n)
}

/// The units a row may stand for: a library item's, by its row's key, with its nodes.
fn rows(prog: &Program) -> impl Iterator<Item = (Unit<'_>, &str, Vec<ExprId>)> {
    let library: HashSet<_> = (prog.items().filter(|i| prog.library(i.span().file)))
        .filter_map(|i| Some((i.span().item, i.name()?)))
        .collect();
    unit_bodies(prog).filter_map(move |(unit, item, bodies)| {
        let name = key(unit)?;
        (library.contains(&(item, name))).then(|| (unit, name, nodes(&bodies)))
    })
}

/// What the table knows of a program's library.
pub(crate) struct Embedded<'p> {
    literals: Literals,
    /// The units with a row: their check, in the whole of std, reported nothing and gave
    /// `literals` all that a check here would.
    units: HashSet<Unit<'p>>,
}

impl Embedded<'_> {
    /// Whether the table stands for `unit`'s check. A run checks any other library unit itself:
    /// a closure's, or a copy at rows std has no use of.
    pub(in crate::check) fn covers(&self, unit: Unit<'_>) -> bool {
        self.units.contains(&unit)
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
pub(crate) fn facts(prog: &Program) -> Option<Embedded<'_>> {
    if prog.std_files.is_empty() || prog.std_files.iter().any(|f| f.embedded().is_none()) {
        return None;
    }
    read(prog, include_str!("../stdlib/checked.txt"))
}

impl Report {
    pub(crate) fn include_embedded(&mut self, table: Embedded<'_>) {
        let mut library = table.literals;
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

fn read<'p>(prog: &'p Program, snapshot: &str) -> Option<Embedded<'p>> {
    let mut lines = snapshot.lines();
    if lines.next()? != VERSION {
        return None;
    }
    // A unit whose nodes have no facts is its name alone.
    let entries: HashMap<_, _> = lines
        .map(|l| l.split_once(' ').unwrap_or((l, "")))
        .collect();
    let mut all = Embedded {
        literals: Literals::default(),
        units: HashSet::new(),
    };
    for (unit, name, ids) in rows(prog) {
        let Some(&hex) = entries.get(name) else {
            continue;
        };
        all.units.insert(unit);
        if hex.is_empty() {
            continue;
        }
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
        all.literals.extend(&facts);
    }
    Some(all)
}

/// The table of `prog`'s library, from a check of all of it; the facts that check gave units
/// without a row; and all it gave.
#[cfg(test)]
fn write(prog: &Program) -> (String, [Literals; 2]) {
    use std::fmt::Write;
    let items = prog.items().map(|i| i.span().item).collect();
    let (driver, diags) =
        Driver::check_program_cancellable(prog, None, Some(&items), None, None, None).unwrap();
    assert!(diags.is_empty(), "{diags:?}");
    let (report, _, _) = driver.report(diags);
    let mut by_unit = HashMap::new();
    for entry in &report.memo.entries {
        by_unit.insert(&*entry.unit, &entry.literals);
    }
    let mut lines = BTreeMap::new();
    for (u, name, ids) in rows(prog) {
        let Some(lits) = by_unit.get(&UnitName::of(u)) else {
            continue;
        };
        let facts = run_facts(lits);
        let mut hex = String::new();
        if facts != Literals::default() {
            let facts = remap(facts, |k| {
                Some(ExprId {
                    item: ItemId::FILE,
                    local: ids.iter().position(|&i| i == k)? as u32,
                })
            })
            .expect("a node of its unit");
            hex.push(' ');
            for b in encode_facts(&facts).unwrap_or_else(|| panic!("{u:?}: {facts:?}")) {
                write!(hex, "{b:02x}").unwrap();
            }
        }
        assert!(lines.insert(name, hex).is_none(), "{u:?} twice");
    }
    let mut rowless = Literals::default();
    for (u, item, _) in unit_bodies(prog) {
        let (Unit::Fn(n) | Unit::Extern(n) | Unit::Handler(n) | Unit::Drop(n) | Unit::Const(n)) = u;
        if let Some(lits) = by_unit.get(&UnitName::of(u))
            && !lines.contains_key(n)
        {
            let facts = run_facts(lits);
            // `check_units` finds each of these but a trait bound's handler, which has no facts.
            let bound = prog
                .canon_bounds
                .iter()
                .any(|h| h.span.item == item && h.name == n);
            assert!(!bound || facts == Literals::default(), "{u:?}: {facts:?}");
            rowless.extend(&facts);
        }
    }
    let mut table = format!("{VERSION}\n");
    for (name, hex) in lines {
        writeln!(table, "{name}{hex}").unwrap();
    }
    (table, [rowless, run_facts(&report.literals)])
}

/// A check of `prog` over what `table` knows of it gives the facts of its whole check.
#[cfg(test)]
fn assert_same(prog: &Program, table: &str) {
    let live = report(prog, None, None).expect("uncancellable");
    assert!(live.diags.is_empty(), "{:?}", live.diags);
    let known = read(prog, table).expect("a table of this std");
    let persisted = Persisted {
        key: &certificate_key(prog),
        certs: None,
        embedded: Some(&known),
    };
    let (mut r, _) = report_certified(prog, None, &persisted, None).expect("uncancellable");
    assert!(r.diags.is_empty(), "{:?}", r.diags);
    r.include_embedded(known);
    assert_eq!(run_facts(&r.literals), run_facts(&live.literals));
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
    assert_ne!(library.literals, Literals::default());
    let live = run_facts(&report(prog, None, None).expect("uncancellable").literals);
    let persisted = Persisted {
        key: &certificate_key(prog),
        certs: None,
        embedded: Some(&library),
    };
    let (mut r, _) = report_certified(prog, None, &persisted, None).expect("uncancellable");
    assert!(r.diags.is_empty(), "{:?}", r.diags);
    assert_ne!(run_facts(&r.literals), live);
    r.include_embedded(library);
    assert_eq!(run_facts(&r.literals), live);
}

/// A unit the table lacks is checked, whoever reaches it: with any one row of those `BUF`
/// reaches gone, the check of the rest gives the same facts.
#[cfg(test)]
#[test]
fn a_unit_the_table_lacks_is_checked() {
    let opts = crate::surface::LoadOptions::default();
    let an = crate::Analysis::load("main.weir", BUF, &crate::surface::NoFiles, opts);
    let prog = an.program().expect("elaborates");
    let table = include_str!("../stdlib/checked.txt");
    let names: HashSet<&str> = rows(prog).map(|(_, n, _)| n).collect();
    let mut gone = 0;
    for row in table.lines().skip(1) {
        // With facts, and of the program.
        if row.split_once(' ').is_some_and(|(n, _)| names.contains(n)) {
            assert_same(prog, &table.replacen(&format!("\n{row}\n"), "\n", 1));
            gone += 1;
        }
    }
    assert!(gone > 2);
}

/// A closure literal's code is named by its item's number in the load, so a library's closure
/// may have in one program the name another had where the table was written: it is checked, and
/// neither loses its facts nor takes the other's.
#[cfg(test)]
#[test]
fn a_closure_takes_no_facts_by_its_name() {
    const ASK: &str = "fn ask<P: Fn(u8) -> Bool>(p: P, x: u8) -> Bool with P::E { p(x) }\n";
    const F: &str =
        "pub fn f(x: u8) -> Bool { ask(|y: u8| { let z = 200 + 1; y == 7 && z > 9 }, x) }\n";
    const G: &str = "pub fn g(x: u8) -> Bool { ask(|y: u8| y == 3 && y < 9, x) }\n";
    struct Lib(String);
    impl crate::surface::Loader for Lib {
        fn load(&self, path: &std::path::Path) -> Option<String> {
            path.ends_with("lib.weir").then(|| self.0.clone())
        }
    }
    let program = |lib: String, main: &str| {
        let opts = crate::surface::LoadOptions::default();
        let an = crate::Analysis::load("main.weir", main, &Lib(lib), opts);
        let mut prog = an.into_program().unwrap_or_else(|e| panic!("{e:?}"));
        // The table's writer and reader take the module for one of std's.
        let lib = prog.fns.iter().find(|f| f.name.starts_with("ask"));
        prog.std_files.push(lib.expect("ask").span.file);
        prog
    };
    let whole = program(
        format!("{ASK}{F}{G}"),
        "use lib::{f, g};\nfn main() -> Bool { f(1) || g(2) }\n",
    );
    let one = program(
        format!("{ASK}{G}"),
        "use lib::{g};\nfn main() -> Bool { g(2) }\n",
    );
    let closures = |p: &Program| -> Vec<String> {
        (p.handlers.iter().map(|h| h.name.clone()))
            .filter(|n| n.contains(crate::syntax::CLOSURE_STRUCT))
            .collect()
    };
    let taken = closures(&one);
    assert_eq!(taken.len(), 1);
    assert!(closures(&whole).contains(&taken[0]), "another's name");
    let (table, _) = write(&whole);
    let known = read(&one, &table).expect("read");
    let g = one.fns.iter().find(|f| f.name.starts_with("g"));
    assert!(known.covers(Unit::Fn(&g.expect("g").name)), "{table}");
    assert!(!known.covers(Unit::Handler(&taken[0])), "{table}");
    assert_same(&one, &table);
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
    assert!(facts(&prog).is_none());
}

#[cfg(test)]
#[test]
fn checked_std_facts() {
    use crate::surface::{LoadOptions, NoFiles, StdLoad};
    let mut source = String::new();
    for (file, _) in crate::stdlib::FILES {
        if let Some(m) = file.strip_suffix(".weir") {
            source += &format!("use std::{}::{{}};\n", m.replace('/', "::"));
        }
    }
    let opts = LoadOptions {
        library: true,
        std: StdLoad::Whole,
        ..Default::default()
    };
    let an = crate::Analysis::load("all.weir", &source, &NoFiles, opts);
    let prog = an.program().expect("all embedded std elaborates");
    let (expected, [rowless, live]) = write(prog);
    let mut all = read(prog, &expected).expect("just written").literals;
    all.extend(&rowless);
    assert_eq!(all, live);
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
