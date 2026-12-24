//! What the skill `skills/weir` promises a reader who has the binary alone: every command, option
//! and std item its pages name exists, their programs check with no warning, print what they show
//! and pass their tests, and SKILL.md stays short enough to be read whole (tests/fmt.rs has the
//! programs' layout). And the lookup it sends that reader to, `weir doc <name>` and `weir doc
//! --search`.

use std::path::Path;

use super::{ROOT, commands, common, run, weir_in, weir_root};
use common::SKILL_PAGES;
use weir::doc::doctest::footer;
use weir::doc::lookup::{Query, answer};

/// `weir doc <name>`'s stdout, for a name std or a guide has, run where no file or directory has
/// it (the root holds `std`, which is then the path it is).
fn shown(name: &str) -> String {
    let (code, out, err) = weir_in(&Path::new(ROOT).join("skills"), &["doc", name]);
    assert_eq!((code, err.as_str()), (0, ""), "{name}: {out}");
    out
}

/// A module is its doc comment and a line an item; a type its declaration, doc comment and
/// methods, those of a built-in type taken from the module that has them; a method its row and its
/// example, under its `impl`. A path's last segments name it as well as the whole.
#[test]
fn doc_shows_one_item_of_std() {
    let module = shown("std::map");
    assert!(
        module.starts_with("std::map\n\n")
            && module.contains("\n- `struct HashMap`: ")
            && module.contains(" Has len, is_empty, "),
        "{module}"
    );
    let time = shown("std::time");
    assert!(
        time.contains("\n- `fn sleep(d: Duration) with Clock`: "),
        "{time}"
    );
    // A type's constants are found as its methods are.
    assert!(
        shown("Duration::ZERO").contains("pub const ZERO: Duration = Duration { ns: 0 }"),
        "{time}"
    );
    assert!(
        shown("Duration").contains("\nConstants:\n\n- `const HOUR: Duration = "),
        "{time}"
    );
    let map = shown("HashMap");
    assert_eq!(map, shown("std::map::HashMap"));
    assert!(
        map.contains("pub struct HashMap<K, V>") && map.contains("\nMethods:\n\n- `fn "),
        "{map}"
    );
    let method = shown("HashMap::get_or_insert_view");
    assert!(
        method.starts_with("std::map::HashMap::get_or_insert_view\n\n```weir\nimpl<")
            && method.contains("with Alloc in r\n```")
            && method.contains("fn main()"),
        "{method}"
    );
    // A doc comment's links are text.
    assert!(
        !method.contains("[`HashMap::get_or_insert_from`]"),
        "{method}"
    );
    let option = shown("Option");
    assert!(option.contains("- `const fn unwrap_or("), "{option}");
    let op = shown("Net::recv_errno");
    assert!(op.starts_with("std::net::Net::recv_errno\n"), "{op}");
    let all = shown("std");
    assert!(
        all.contains("std::map  ") && all.contains("std::task  "),
        "{all}"
    );
}

/// A name several entries share is a line for each, unless one alone is an item, which is shown
/// with the others named; a name none has is exit 2 and the nearest, else the search.
#[test]
fn doc_answers_a_shared_and_an_unknown_name() {
    let many = shown("insert");
    for path in [
        "std::map::HashMap::insert  fn insert(",
        "std::btree::BTreeMap::insert  fn ",
    ] {
        assert!(many.contains(path), "{many}");
    }
    let string = shown("String");
    assert!(
        string.starts_with("std::string::String\n")
            && string.contains("\nAlso: std::json::Json::String"),
        "{string}"
    );
    let (code, out, err) = weir_root(&["doc", "HashMap::insrt"]);
    assert_eq!((code, out.as_str()), (2, ""), "{err}");
    assert!(
        err.starts_with(
            "weir: std has no `HashMap::insrt`; the nearest: `std::map::HashMap::insert`\n"
        ),
        "{err}"
    );
    let (code, _, err) = weir_root(&["doc", "Zyzzyva::frobnicate"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("`weir doc --search frobnicate`"), "{err}");
    let (code, _, err) = weir_root(&["doc", "--out", "x", "HashMap"]);
    assert_eq!(code, 2, "{err}");
}

/// A guide's name lists its sections, a section's address prints its text and names those below
/// it, and an address it lacks is exit 2.
#[test]
fn doc_prints_a_section_of_a_guide() {
    let list = shown("reference");
    assert!(
        list.contains("\nreference:3.8  Closures\n") && list.contains("\nreference:6  Effects"),
        "{list}"
    );
    let closures = shown("reference:3.8");
    assert!(
        closures.starts_with("### 3.8 Closures\n") && !closures.contains("### 3.9"),
        "{closures}"
    );
    let effects = shown("reference:6");
    assert!(
        effects.starts_with("## 6. ")
            && (effects.trim_end()).ends_with("reference:6.8  Effect-generic handlers"),
        "{effects}"
    );
    assert!(shown("idioms:0").contains("| Instead of | Write |"));
    let (code, _, err) = weir_root(&["doc", "idioms:99"]);
    assert_eq!(code, 2, "{err}");
    assert!(err.contains("`weir doc idioms` lists them"), "{err}");
}

/// The search ranks a name above a mention, keeps what answers the most of the words, and names
/// the guides' sections after std's items.
#[test]
fn doc_searches_std_and_the_guides() {
    let (code, out, err) = weir_root(&["doc", "--search", "sha256"]);
    assert_eq!((code, err.as_str()), (0, ""), "{out}");
    assert!(out.to_lowercase().starts_with("std::hash::sha256"), "{out}");
    let (_, out, _) = weir_root(&["doc", "--search", "Closures"]);
    assert!(out.contains("\nreference:3.8  Closures\n"), "{out}");
    let (_, both, _) = weir_root(&["doc", "--search", "binary", "search"]);
    assert!(both.starts_with("std::buf::Buf::binary_search  "), "{both}");
    let (code, _, err) = weir_root(&["doc", "--search", "zyzzyva"]);
    assert_eq!(code, 2, "{err}");
    let (code, _, err) = weir_root(&["doc", "--search"]);
    assert_eq!(code, 2, "{err}");
}

fn page(path: &str) -> String {
    std::fs::read_to_string(Path::new(ROOT).join(path)).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The programs of the skill's pages, each with where it opens, then what the pages write between
/// backticks outside them.
fn programs_and_spans() -> (Vec<(String, String)>, Vec<String>) {
    let (mut programs, mut spans) = (Vec::new(), Vec::new());
    for path in SKILL_PAGES {
        let text = page(path);
        let lines: Vec<&str> = text.lines().collect();
        let mut i = 0;
        while i < lines.len() {
            match common::fence(&lines, i) {
                Some((_, program, end)) => {
                    programs.push((format!("{path}:{}", i + 1), program + "\n"));
                    i = end;
                }
                None => {
                    spans.extend(lines[i].split('`').skip(1).step_by(2).map(str::to_string));
                    i += 1;
                }
            }
        }
    }
    (programs, spans)
}

/// It is loaded whole each time it is used: under 500 lines, and near 5,000 tokens at the 3.5
/// bytes a token its text takes. The front matter is what the Agent Skills format takes, and it
/// links each of its other pages.
#[test]
fn skill_is_short_and_well_formed() {
    let text = page(SKILL_PAGES[0]);
    let (front, body) = (text.strip_prefix("---\n"))
        .and_then(|t| t.split_once("\n---\n"))
        .expect("front matter");
    assert!(front.starts_with("name: weir\ndescription: "), "{front}");
    let description = (front
        .split_once("description: >-\n")
        .expect("a description")
        .1)
        .lines()
        .take_while(|l| l.starts_with(' '))
        .map(str::trim)
        .collect::<Vec<_>>()
        .join(" ");
    assert!(description.len() <= 1024, "{}", description.len());
    assert!(
        body.lines().count() < 500 && body.len() < 18_000,
        "{}",
        body.len()
    );
    for other in &SKILL_PAGES[1..] {
        let name = other
            .strip_prefix("skills/weir/")
            .expect("a page beside it");
        assert!(body.contains(&format!("({name})")), "{name}");
    }
}

/// Each command it writes exists with the options it gives, and each lookup it writes answers.
#[test]
fn skill_names_commands_that_exist() {
    let commands = commands();
    let (_, spans) = programs_and_spans();
    let written: Vec<&String> = spans.iter().filter(|s| s.starts_with("weir ")).collect();
    assert!(written.len() >= 10, "{written:?}");
    for span in written {
        let words: Vec<&str> = span.split_whitespace().skip(1).collect();
        assert!(commands.iter().any(|c| c == words[0]), "{span}");
        let (_, help, _) = weir_root(&[words[0], "--help"]);
        for option in words.iter().filter(|w| w.starts_with('-') && w.len() > 2) {
            assert!(help.contains(option), "{span}: {option}");
        }
        if matches!(words[0], "doc" | "explain") && !span.contains('<') {
            let (code, _, err) = weir_root(&words);
            assert_eq!(code, 0, "{span}: {err}");
        }
    }
}

/// Each std path it writes, a `{…}` list of names expanded, is an item or a module of std.
#[test]
fn skill_names_std_items_that_exist() {
    let (_, spans) = programs_and_spans();
    let mut paths = Vec::new();
    for span in spans.iter().filter(|s| s.starts_with("std::")) {
        match span.split_once("::{") {
            Some((module, names)) => paths.extend(
                (names.trim_end_matches('}').split(", ")).map(|n| format!("{module}::{n}")),
            ),
            None => paths.push(span.split('(').next().unwrap_or(span).to_string()),
        }
    }
    assert!(paths.len() >= 40, "{paths:?}");
    let missing: Vec<String> = (paths.into_iter())
        .filter_map(|p| answer(&Query::Name(p)).err())
        .collect();
    assert!(missing.is_empty(), "{}", missing.join("\n"));
}

/// Each program checks and warns of nothing, prints the `//> ` lines that close it, and passes
/// the tests it carries; one with neither would show nothing and is refused.
#[test]
fn skill_programs_do_what_they_show() {
    let (programs, _) = programs_and_spans();
    assert!(programs.len() >= 7, "{}", programs.len());
    for (at, program) in &programs {
        let tested = program.contains("#[test]");
        let check: &[&str] = match program.contains("\nfn main(") {
            true => &["check"],
            false => &["check", "--lib"],
        };
        let (code, out, err) = run("main.weir", program, check);
        assert_eq!((code, out.as_str(), err.as_str()), (0, "ok\n", ""), "{at}");
        let shown = footer(program);
        assert!(tested || shown.is_some(), "{at} shows nothing");
        if let Some(shown) = shown {
            let (_, out, _) = run("main.weir", program, &["run"]);
            let trimmed = |s: &str| -> Vec<String> {
                s.trim_end().lines().map(|l| l.trim_end().into()).collect()
            };
            assert_eq!(trimmed(&out), trimmed(&shown), "{at}");
        }
        if tested {
            let (code, out, err) = run("main.weir", program, &["test"]);
            assert_eq!(code, 0, "{at}: {out}{err}");
        }
    }
}
