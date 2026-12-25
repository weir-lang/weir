//! The top-level `pub` items of std's modules, by name: what `stdlib::module_of`'s table is
//! generated from (build.rs, which includes this file and so takes nothing else of the crate) and
//! checked against (`stdlib`'s tests, over the embedded `FILES`).

/// The keywords opening an item `module_of` answers for.
const KINDS: [&str; 9] = [
    "struct", "enum", "fn", "effect", "trait", "handler", "const", "limit", "row",
];

/// Which items an index holds.
#[derive(Clone, Copy)]
pub enum Items {
    /// Every kind of `KINDS`.
    Any,
    /// The `pub trait`s alone.
    Traits,
    /// The `pub fn`s a `#[builtin]` line declares (surface.md §3 "Built-in declarations").
    Builtins,
}

/// Each name a line `pub <kind> <name>` of `text` declares for a kind of `which`, in file order.
fn pub_items(text: &str, which: Items) -> impl Iterator<Item = &str> {
    let mut builtin = false;
    text.lines().filter_map(move |l| {
        let after_attr = std::mem::replace(&mut builtin, l == "#[builtin]");
        let rest = l.strip_prefix("pub ")?;
        // `pub const fn f` is a function (R-Comptime clause 8), `pub const N` a constant.
        let rest = rest
            .strip_prefix("const ")
            .filter(|r| r.starts_with("fn "))
            .unwrap_or(rest);
        let mut words = rest.split(|c: char| !(c.is_alphanumeric() || c == '_'));
        let kind = words.next()?;
        let wanted = match which {
            Items::Any => KINDS.contains(&kind),
            Items::Traits => kind == "trait",
            Items::Builtins => after_attr && kind == "fn",
        };
        match wanted {
            true => words.find(|w| !w.is_empty()),
            false => None,
        }
    })
}

/// `module_of`'s answers over `modules`, each a module's name and text in std's file order: each
/// item of `which` with the first module declaring it, sorted by item name.
pub fn index<'a>(
    modules: impl IntoIterator<Item = (&'a str, &'a str)>,
    which: Items,
) -> Vec<(&'a str, &'a str)> {
    let mut items: Vec<(&str, &str)> = (modules.into_iter())
        .flat_map(|(module, text)| pub_items(text, which).map(move |item| (item, module)))
        .collect();
    // Stable, so the first module in file order stays first among an item's.
    items.sort_by_key(|&(item, _)| item);
    items.dedup_by_key(|&mut (item, _)| item);
    items
}
