//! Interface text (R-Interface, R-NoAmbient): the line vocabulary of `weir interface`, how an
//! item's entry prints and reads back as text, how committed `.iface` text differs from the
//! current one (`diff`), and how one interface compares with another (`Order`). Reads text and
//! syntax only; what an item's lines say is rendered from its summary in `iface`.

use super::*;

/// How an interface compares with another of the same function (`below`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// The same in every component.
    Same,
    /// Below the other in every component and strictly below in one: callers are checked
    /// against more than this one needs (a declaration that may be narrowed).
    Narrower,
    /// Above the other in some component: callers of the other could break.
    Wider,
}

/// How a line says what a parameter's `&mut`s may come to hold (`InstSummary::gains`, R-Store
/// clauses 4, 18): the parameters whose borrows the body may store there, itself where it may
/// store in one part of it what another brings, or `EVERYTHING` handed. With no line, nothing where
/// it may have one (`Checker::told_of`), else anything.
pub(super) const STORES_IN: &str = "stores in ";
pub(super) const EVERYTHING: &str = "everything";
/// How a line names the parameters whose own storage a result of a type parameter's type may
/// borrow, or `NOTHING_HELD` (`InstSummary::returned`, R-Store clause 19). With no line, of each
/// that is a borrow.
pub(super) const HOLDS_BORROW: &str = "result holds a borrow of ";
pub(super) const NOTHING_HELD: &str = "nothing";
/// How a line names a capability the body enters, or a callback it `CALLS`, beside what writes
/// region storage, one of the two in a task that may run on another thread, and the writers
/// (`InstSummary::beside_tasks`, R-Spawn clause 28): the storage it writes itself, what it writes
/// `THROUGH`, a capability or `A_BACKING` of an owner it is handed, and the callback parameters
/// whose closures may, `CALLING` them.
pub(super) const ENTERS: &str = "enters ";
pub(super) const CALLS: &str = "calls ";
pub(super) const BESIDE_TASKS: &str = " beside a task while writing ";
pub(super) const THROUGH: &str = "through ";
pub(super) const CALLING: &str = "by a call of ";
pub(super) const A_BACKING: &str = "a backing";
/// How a callback line says some call of the callback runs under a lock
/// (`CallbackSummary::locked`, R-Envelope clause 8).
pub(super) const LOCKED: &str = "runs under a lock";
/// How a callback line says some of what pins it is handed to it (`CallbackSummary::handed`,
/// R-Migrate clause 6).
pub(super) const HANDED: &str = "handed what may not move";
/// The same of what may not where a type parameter's values may not
/// (`CallbackSummary::handed_of`).
pub(super) const HANDED_OF: &str = "handed values of ";
/// How a callback line says code on the path of an abort out of the closure supplied may move
/// the task (`CallbackSummary::aborts_held`, R-Migrate clause 10).
pub(super) const ABORTS_HELD: &str = "its aborts carried across a move: ";
/// How a callback line names the executors whose tasks call it (`CallbackSummary::tasks`,
/// `task_local`; R-Held clause 8).
pub(super) const TASKS: &str = "called in tasks of ";
pub(super) const TASK_LOCAL: &str = "called in a task of its own executor";
/// How a callback line says which capabilities it is handed as which of its own
/// (`CallbackSummary::cleanup_on`), that it runs as cleanup (`in_cleanup`), and on which of its
/// own a closure supplied may not suspend as cleanup (`quiet`; R-Envelope clause 5).
pub(super) const CLEANUP_ON: &str = "its cleanup may suspend on ";
pub(super) const IN_CLEANUP: &str = "called as cleanup";
pub(super) const QUIET: &str = "its cleanup may not suspend on ";

/// How a callback line says which capabilities it is called with, as which of its own
/// (`CallbackSummary::given`), and one it is called with that is no parameter of the function.
pub(super) const GIVEN: &str = "given ";
pub(super) const MADE: &str = "its own";
/// How a callback line names the regions its function's own instances write inside it
/// (`CallbackSummary::given_puts`).
pub(super) const GIVEN_PUTS: &str = "its own write regions ";

/// How a line names a loan of a capability (`Loans`, R-Loan clause 12), a receiver apart, that it
/// conflicts under a `shared` receiver too, and that it is held where a backing over another
/// capability runs (`LoanOf::Reach`).
pub(super) const LOAN: &str = "loan of ";
pub(super) const RECEIVER: &str = "receiver of ";
pub(super) const EXCLUSIVE: &str = " (exclusive)";
pub(super) const OVER: &str = " across a backing over ";

/// One item's interface: its header line, whether the item is `pub`, and its indented lines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ItemInterface {
    /// Which item this is the interface of.
    pub item: InterfaceItem,
    /// Where the item is declared: its `fn`'s, handler's or `const`'s span, a drop glue's
    /// struct's.
    pub decl: Span,
    pub header: String,
    pub public: bool,
    pub lines: Vec<Line>,
}

/// One indented line of an interface and what it states.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub part: Part,
    pub text: String,
}

/// What an interface line states, in the order lines come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Part {
    /// A capability parameter's bound (R-Bound).
    Bound,
    /// A summary fact that is not a callback's.
    Fact,
    /// A callback parameter's envelope and what the body does with it.
    Callback,
    /// A handler's answer bound, resume envelope and `with` facts.
    Handler,
}

/// The item an interface belongs to, by Core W name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InterfaceItem {
    Fn(String),
    Handler(String),
    /// A struct's drop glue.
    Drop(String),
    /// A `const`: its value (systems.md §12.3).
    Const(String),
}

impl InterfaceItem {
    pub fn name(&self) -> &str {
        match self {
            InterfaceItem::Fn(n)
            | InterfaceItem::Handler(n)
            | InterfaceItem::Drop(n)
            | InterfaceItem::Const(n) => n,
        }
    }
}

impl fmt::Display for ItemInterface {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "{}", self.header)?;
        for l in &self.lines {
            writeln!(f, "  {}", l.text)?;
        }
        Ok(())
    }
}

/// The text `weir interface` prints: every item, in header order, separated by blank lines.
pub fn render<'a>(items: impl IntoIterator<Item = &'a ItemInterface>) -> String {
    join(items, "\n")
}

/// The comment lines a committed `.iface` starts with: what the file is, what writes it and when
/// to read it. The reader skips `#` lines before the first entry; R-Interface compares the whole
/// text, so a header that differs is a layout difference `weir interface --bless` rewrites.
pub const HEADER: &str = "\
# The committed interface of this module (R-Interface): each `pub fn` and `pub const` entry is
# what every caller outside the module is checked against. `weir interface --bless` rewrites it;
# review its diff with the code's, and a dependency's on every upgrade.
";

/// The line a committed `.iface` of a module with no `pub fn` or `pub const` has after `HEADER`.
pub const NOTHING: &str = "# This module has no `pub fn` or `pub const`: it commits nothing.\n";

/// A committed `.iface`'s text for the `pub` items `items` (`weir interface --bless`): `HEADER`,
/// then a blank line and the entries `render` prints, or `NOTHING` when there are none.
pub fn file_text<'a>(items: impl IntoIterator<Item = &'a ItemInterface>) -> String {
    with_header(render(items))
}

/// `HEADER` before `entries`, interface text: `NOTHING` when it is empty.
fn with_header(entries: String) -> String {
    match entries.is_empty() {
        true => format!("{HEADER}{NOTHING}"),
        false => format!("{HEADER}\n{entries}"),
    }
}

/// How a `pub` item's interface differs from the committed one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Change<'a> {
    /// Only the current program has an entry for this item: that item.
    Added(&'a ItemInterface),
    /// Only the committed text has an entry for a `pub` item of this name: the name.
    Removed(&'a str),
    /// Both have an entry under the same header, with different lines: the current item.
    Changed(&'a ItemInterface),
    /// Both have an entry for the item, under different headers: the current item and the
    /// committed header.
    Signature(&'a ItemInterface, &'a str),
}

/// One `pub` item whose interface differs: the lines only the committed entry has
/// (`removed`) and those only the current item has (`added`), by a longest common
/// subsequence of the two, so a repeated or reordered line is a difference too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hunk<'a> {
    pub header: &'a str,
    pub change: Change<'a>,
    pub removed: Vec<&'a str>,
    pub added: Vec<&'a str>,
    /// For a changed entry: how the current interface compares with the committed one
    /// (`Order`), or the committed line that does not read back and why; `None` for any other
    /// change.
    pub order: Option<Result<Order, (&'a str, String)>>,
}

impl<'a> Hunk<'a> {
    fn new(header: &'a str, change: Change<'a>, old: &[&'a str], new: &[&'a str]) -> Self {
        // `lcs[i][j]`: the longest common subsequence of `old[i..]` and `new[j..]`.
        let mut lcs = vec![vec![0usize; new.len() + 1]; old.len() + 1];
        for i in (0..old.len()).rev() {
            for j in (0..new.len()).rev() {
                lcs[i][j] = match old[i] == new[j] {
                    true => lcs[i + 1][j + 1] + 1,
                    false => lcs[i + 1][j].max(lcs[i][j + 1]),
                };
            }
        }
        let (mut removed, mut added) = (Vec::new(), Vec::new());
        let (mut i, mut j) = (0, 0);
        while i < old.len() || j < new.len() {
            if i < old.len() && j < new.len() && old[i] == new[j] {
                (i, j) = (i + 1, j + 1);
            } else if j == new.len() || (i < old.len() && lcs[i + 1][j] >= lcs[i][j + 1]) {
                removed.push(old[i]);
                i += 1;
            } else {
                added.push(new[j]);
                j += 1;
            }
        }
        Hunk {
            header,
            change,
            removed,
            added,
            order: None,
        }
    }
}

/// `@@ header`, `+ header`/`- header` for an added/removed item (both for a changed
/// signature), then `-   `/`+   ` lines.
impl fmt::Display for Hunk<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "@@ {}", self.header)?;
        match self.change {
            Change::Added(_) => write!(f, "\n+ {}", self.header)?,
            Change::Removed(_) => write!(f, "\n- {}", self.header)?,
            Change::Signature(_, old) => write!(f, "\n- {old}\n+ {}", self.header)?,
            Change::Changed(_) => {}
        }
        for l in &self.removed {
            write!(f, "\n-   {l}")?;
        }
        for l in &self.added {
            write!(f, "\n+   {l}")?;
        }
        Ok(())
    }
}

/// What committed interface text holds, which decides what else it may hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Holds {
    /// A package's `.iface`: exactly what `render` prints for the items given, nothing else
    /// (R-Interface), so a reviewer reads the interface the checker compares: the `pub` ones,
    /// and the row of each other that runs for a depender (`rows`).
    Pub,
    /// What `weir interface` prints, every item's entry; only the `pub` ones are compared.
    All,
}

/// Why a line of committed interface text is not one `render` prints.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Defect {
    /// Neither an entry's header nor one of its lines nor the blank line between entries.
    NotInterface,
    /// The entry of a function that is neither `pub` nor run for a depender, in text that holds
    /// such items only.
    NotPub,
    /// That of a drop glue or a handler that runs for no depender, or with no row.
    NotRun,
    /// A second entry for an item: the line of the first.
    Repeats(usize),
    /// Every entry agrees, but the text is not `render`'s from this line: entry order, blank
    /// lines, line endings or the final newline.
    Layout,
}

/// A line of committed interface text that `render` would not print: its 1-based number, its
/// text and why.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Malformed<'a> {
    pub line: usize,
    pub text: &'a str,
    pub defect: Defect,
}

impl fmt::Display for Malformed<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (n, t) = (self.line, self.text);
        match self.defect {
            Defect::NotInterface => write!(f, "line {n} is not an interface line: `{t}`"),
            Defect::NotPub => write!(
                f,
                "line {n} is the entry of an item that is not `pub`: `{t}`"
            ),
            Defect::NotRun => write!(
                f,
                "line {n} is the row of code that runs for no other module, or with no row: `{t}`"
            ),
            Defect::Repeats(first) => {
                write!(f, "line {n} repeats the entry at line {first}: `{t}`")
            }
            Defect::Layout => write!(
                f,
                "line {n} is not as `weir interface --bless` writes it (its `#` header, entry \
                 order, blank lines, line endings or the final newline)"
            ),
        }
    }
}

/// How committed interface text differs from the current program's `pub` items: its malformed
/// lines, then one hunk per item whose entry differs, in header order.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Diff<'a> {
    pub malformed: Vec<Malformed<'a>>,
    pub hunks: Vec<Hunk<'a>>,
    /// Changed entries the current interfaces stay below (`Order::Narrower`, or `Same` when
    /// written otherwise): declarations their bodies leave room under, which callers keep
    /// reading (R-Interface); the committed entry may be narrowed to the current one.
    pub narrowable: Vec<Hunk<'a>>,
}

impl Diff<'_> {
    pub fn is_empty(&self) -> bool {
        self.malformed.is_empty() && self.hunks.is_empty()
    }
}

/// An item's key in interface text: its kind's keyword and its name. Headers render as
/// `[pub ]kind name…`, the name an identifier, so the key is what identifies the item.
type Key<'a> = (&'a str, &'a str);

const KINDS: [&str; 4] = ["fn", "const", "handler", "drop"];

/// `header`'s key and whether it is `pub`, if it is a header `render` prints.
fn header_key(header: &str) -> Option<(Key<'_>, bool)> {
    let (public, rest) = match header.strip_prefix("pub ") {
        Some(r) => (true, r),
        None => (false, header),
    };
    // `const fn` is a function's (R-Comptime clause 8); `const N` a constant's.
    let rest = rest
        .strip_prefix("const ")
        .filter(|r| r.starts_with("fn "))
        .unwrap_or(rest);
    let (kind, rest) = rest.split_once(' ')?;
    let kind = *KINDS.iter().find(|k| **k == kind)?;
    if public && !matches!(kind, "fn" | "const") {
        return None;
    }
    let end = rest.find(|c: char| !(c.is_alphanumeric() || c == '_'));
    let name = &rest[..end.unwrap_or(rest.len())];
    (!name.is_empty()).then_some(((kind, name), public))
}

fn item_key(i: &ItemInterface) -> Key<'_> {
    let kind = match i.item {
        InterfaceItem::Fn(_) => "fn",
        InterfaceItem::Const(_) => "const",
        InterfaceItem::Handler(_) => "handler",
        InterfaceItem::Drop(_) => "drop",
    };
    (kind, i.item.name())
}

/// One entry of committed interface text: the 1-based line of its header, the header, whether it
/// is `pub`, and its lines.
struct Committed<'a> {
    at: usize,
    header: &'a str,
    public: bool,
    lines: Vec<&'a str>,
}

/// The entries of `text` by key, and its malformed lines. `#` lines before the first entry are
/// its header (`HEADER`), which `diff` compares as text. Only the first entry of an item counts;
/// a later one is `Defect::Repeats`, its lines with it.
fn committed(text: &str, holds: Holds) -> (BTreeMap<Key<'_>, Committed<'_>>, Vec<Malformed<'_>>) {
    let mut items: BTreeMap<Key, Committed> = BTreeMap::new();
    let mut first: BTreeMap<Key, usize> = BTreeMap::new();
    let mut bad = Vec::new();
    // The entry whose lines follow: `Some(None)` for one that is not compared.
    let mut at: Option<Option<Key>> = None;
    let mut header = true;
    for (i, l) in text.lines().enumerate() {
        let line = i + 1;
        header &= l.is_empty() || l.starts_with('#');
        if header {
            continue;
        }
        let mut defect = |defect| {
            bad.push(Malformed {
                line,
                text: l,
                defect,
            })
        };
        if l.is_empty() {
            at = None;
            continue;
        }
        if let Some(body) = l.strip_prefix("  ")
            && !body.is_empty()
        {
            match at {
                Some(Some(k)) => items.get_mut(&k).expect("entry").lines.push(body),
                Some(None) => {}
                None => defect(Defect::NotInterface),
            }
            continue;
        }
        let Some((key, public)) = header_key(l) else {
            defect(Defect::NotInterface);
            at = Some(None);
            continue;
        };
        at = Some(None);
        if let Some(&n) = first.get(&key) {
            defect(Defect::Repeats(n));
        } else if !public && holds == Holds::Pub && key.0 == "const" {
            defect(Defect::NotPub);
        } else {
            first.insert(key, line);
            let lines = Vec::new();
            items.insert(
                key,
                Committed {
                    at: line,
                    header: l,
                    public,
                    lines,
                },
            );
            at = Some(Some(key));
        }
    }
    (items, bad)
}

/// The `pub fn` entries of committed `.iface` text: each one's name, header and lines. What
/// is malformed in it is left out here and reported by its package (R-Interface), and an entry
/// that is not `pub` is one of `rows`.
pub fn entries(committed: &str) -> Vec<(&str, &str, Vec<&str>)> {
    let (entries, _) = self::committed(committed, Holds::Pub);
    (entries.into_iter())
        .filter(|((kind, _), c)| *kind == "fn" && c.public)
        .map(|((_, name), c)| (name, c.header, c.lines))
        .collect()
}

/// The entries of committed `.iface` text that are not `pub`, each one's item's name and lines:
/// what runs for a depender that does not name it (R-Ceiling clause 2).
pub fn rows(committed: &str) -> Vec<(&str, Vec<&str>)> {
    let (entries, _) = self::committed(committed, Holds::Pub);
    (entries.into_iter())
        .filter(|(_, c)| !c.public)
        .map(|((_, name), c)| (name, c.lines))
        .collect()
}

/// What a committed `.iface` states of an item of interface `i` that runs for a depender without
/// being `pub`: its header, whose capabilities are its row, if it `takes` any, the type its `with`
/// is fixed to answer, if that is to be read (`answers`), and what it performs with none. `None`
/// when that is nothing.
pub fn row_entry(i: &ItemInterface, takes: bool, answers: bool) -> Option<ItemInterface> {
    let told = |l: &&Line| {
        l.text == RUNS_FOREIGN
            || l.text.starts_with(PERFORMS_AMBIENT)
            || answers && fixed_answer(&l.text).is_some()
    };
    let lines: Vec<Line> = i.lines.iter().filter(told).cloned().collect();
    (takes || !lines.is_empty()).then(|| ItemInterface {
        item: i.item.clone(),
        decl: i.decl,
        header: i.header.clone(),
        public: false,
        lines,
    })
}

/// The type that line `l` of a handler's interface fixes its answer to; `None` of a line that says
/// something else, or only what any answer type of its may do (`answer: R …`).
pub fn fixed_answer(l: &str) -> Option<&str> {
    l.strip_prefix("answer: ").filter(|t| !t.starts_with("R "))
}

/// Committed `.iface` text with `item`'s entry written as the current interface prints it,
/// replacing the committed one or inserted in header order, after `HEADER`: what a fix declaring
/// `item`'s inferred interface writes. Every other entry, and nothing else, is kept as committed.
pub fn with_entry(committed: &str, item: &ItemInterface) -> String {
    let (mut entries, _) = self::committed(committed, Holds::Pub);
    let lines: Vec<&str> = item.lines.iter().map(|l| l.text.as_str()).collect();
    entries.insert(
        item_key(item),
        Committed {
            at: 0,
            header: &item.header,
            public: true,
            lines,
        },
    );
    let mut entries: Vec<&Committed> = entries.values().collect();
    entries.sort_by_key(|c| c.header);
    let mut out = String::new();
    for (i, c) in entries.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        out.push_str(c.header);
        out.push('\n');
        for l in &c.lines {
            out.push_str("  ");
            out.push_str(l);
            out.push('\n');
        }
    }
    with_header(out)
}

/// How the interface `lines` of `pub` function `item` compare with its committed `lines`, both
/// as `render` prints them (`InterfaceReader::order`); `Err` names a committed line that does
/// not read back.
pub type OrderOf<'o> = &'o dyn Fn(&ItemInterface, &[&str]) -> Result<Order, (usize, String)>;

/// Whether two entries' headers declare one signature: a capability written `reserve` in one
/// and used in the other is the same parameter, whose facts the entry carried already
/// (R-UnusedCap clause 6).
pub fn same_header(a: &str, b: &str) -> bool {
    let plain = |h: &str| h.replace("[reserve ", "[").replace(", reserve ", ", ");
    a == b || plain(a) == plain(b)
}

/// A function's header split into its `const` mark (R-Comptime clause 8) and the header
/// without it, which every other component of the signature is read from.
pub fn fn_mark(header: &str) -> (Evaluable, Cow<'_, str>) {
    let (public, rest) = header
        .strip_prefix("pub ")
        .map_or(("", header), |r| ("pub ", r));
    match rest.strip_prefix("const ") {
        Some(r) if r.starts_with("fn ") || r.starts_with("unsafe fn ") => {
            (Evaluable::Declared, Cow::Owned(format!("{public}{r}")))
        }
        Some(_) => (Evaluable::Implied, Cow::Borrowed(header)),
        None => (Evaluable::Implied, Cow::Borrowed(header)),
    }
}

/// Where the `pub` items of `current`, for `Holds::Pub` all of them, differ from `committed`
/// (text `render` printed, holding what `holds` says): each item's entry, header and lines, and
/// for `Holds::Pub` the whole text. A function's changed entry is compared by `order` when given: one the current
/// interface stays below is `narrowable`, not a difference. Empty when they agree.
pub fn diff<'a>(
    committed: &'a str,
    holds: Holds,
    current: impl IntoIterator<Item = &'a ItemInterface>,
    order: Option<OrderOf<'_>>,
) -> Diff<'a> {
    let (mut old, mut malformed) = self::committed(committed, holds);
    let pubs: Vec<&ItemInterface> = (current.into_iter())
        .filter(|i| i.public || holds == Holds::Pub)
        .collect();
    let mut hunks = Vec::new();
    let mut narrowable = Vec::new();
    // The lines each narrowable entry keeps, which the layout check reads in place of the
    // current ones.
    let mut kept: Vec<(&ItemInterface, Vec<&str>)> = Vec::new();
    for &item in &pubs {
        let header = item.header.as_str();
        let lines: Vec<&str> = item.lines.iter().map(|l| l.text.as_str()).collect();
        let (change, old_lines) = match old.remove(&item_key(item)) {
            None => (Change::Added(item), Vec::new()),
            Some(c) if same_header(c.header, header) && c.lines == lines => continue,
            Some(c) if same_header(c.header, header) => (Change::Changed(item), c.lines),
            Some(c) => (Change::Signature(item, c.header), c.lines),
        };
        let mut h = Hunk::new(header, change, &old_lines, &lines);
        if let (Change::Changed(_), InterfaceItem::Fn(_), Some(order)) = (change, &item.item, order)
        {
            let o = (order(item, &old_lines))
                .map_err(|(at, why)| (old_lines.get(at).copied().unwrap_or_default(), why));
            if matches!(o, Ok(Order::Same | Order::Narrower)) {
                h.order = Some(o);
                narrowable.push(h);
                kept.push((item, old_lines));
                continue;
            }
            h.order = Some(o);
        }
        hunks.push(h);
    }
    for ((kind, name), c) in old {
        if c.public {
            hunks.push(Hunk::new(c.header, Change::Removed(name), &c.lines, &[]));
        } else if holds == Holds::Pub {
            malformed.push(Malformed {
                line: c.at,
                text: c.header,
                defect: match kind {
                    "fn" => Defect::NotPub,
                    _ => Defect::NotRun,
                },
            });
        }
    }
    malformed.sort_by_key(|m| m.line);
    hunks.sort_by_key(|h| h.header);
    narrowable.sort_by_key(|h| h.header);
    let mut diff = Diff {
        malformed,
        hunks,
        narrowable,
    };
    if holds == Holds::Pub {
        // `D(X)`: what `file_text` writes, with each narrowable entry's committed lines.
        // R-Interface is one comparison of the committed text with it (decision 635); the
        // clauses above say where a difference is reported.
        let mut entries = String::new();
        for (i, item) in pubs.iter().enumerate() {
            if i > 0 {
                entries.push('\n');
            }
            entries.push_str(&item.header);
            entries.push('\n');
            let lines: Vec<&str> = match kept.iter().find(|(k, _)| std::ptr::eq(*k, *item)) {
                Some((_, ls)) => ls.clone(),
                None => item.lines.iter().map(|l| l.text.as_str()).collect(),
            };
            for l in lines {
                entries.push_str("  ");
                entries.push_str(l);
                entries.push('\n');
            }
        }
        let rendered = with_header(entries);
        let differs = !diff.is_empty();
        debug_assert!(
            !differs || committed != rendered,
            "a difference is one from D(X)"
        );
        if !differs && committed != rendered {
            // Lines with their endings, so a line ending or the final newline differs too.
            let (old, new): (Vec<&str>, Vec<&str>) = (
                committed.split_inclusive('\n').collect(),
                rendered.split_inclusive('\n').collect(),
            );
            let n = (0..)
                .find(|&n| old.get(n) != new.get(n))
                .expect("the texts differ");
            diff.malformed.push(Malformed {
                line: n + 1,
                text: old.get(n).map_or("", |l| l.trim_end_matches(['\r', '\n'])),
                defect: Defect::Layout,
            });
        }
    }
    diff
}

/// The interface lines stating ambient atoms (R-NoAmbient): `may diverge` for `diverge`,
/// `runs foreign code` for `foreign`, and one line listing the rest.
pub(super) fn ambient_lines(ambient: &BTreeSet<String>) -> impl Iterator<Item = String> + '_ {
    let (diverge, foreign) = (GroundAtom::Diverge.name(), GroundAtom::Foreign.name());
    let declared: Vec<&String> = (ambient.iter())
        .filter(|a| *a != foreign && *a != diverge)
        .collect();
    let diverge = ambient.contains(diverge).then(|| MAY_DIVERGE.to_string());
    let foreign = ambient.contains(foreign).then(|| RUNS_FOREIGN.to_string());
    let declared = (!declared.is_empty()).then(|| format!("{PERFORMS_AMBIENT}{}", list(declared)));
    diverge.into_iter().chain(foreign).chain(declared)
}

/// The ambient atoms interface line `l` states, if it is a well-formed ambient line
/// (`ambient_lines`): one naming no atom is not.
pub(super) fn ambient_line(l: &str) -> Option<Vec<String>> {
    if l == MAY_DIVERGE {
        return Some(vec![GroundAtom::Diverge.name().to_string()]);
    }
    if l == RUNS_FOREIGN {
        return Some(vec![GroundAtom::Foreign.name().to_string()]);
    }
    let atoms: Vec<String> = (l.strip_prefix(PERFORMS_AMBIENT)?.split(','))
        .map(|a| a.trim().to_string())
        .collect();
    (!atoms.iter().any(String::is_empty)).then_some(atoms)
}

/// The ambient atoms a committed entry's `lines` state.
pub(super) fn entry_ambient(lines: &[String]) -> BTreeSet<String> {
    lines
        .iter()
        .filter_map(|l| ambient_line(l))
        .flatten()
        .collect()
}

/// The name of the `i`th parameter, `#i` past the end; a surface method's receiver
/// (`syntax::SELF_PARAM`) as its author wrote it.
pub(super) fn nth(name: Option<&str>, i: usize) -> String {
    match name {
        Some(crate::syntax::SELF_PARAM) => "self".into(),
        Some(n) => n.into(),
        None => format!("#{i}"),
    }
}

pub(super) fn row<T: fmt::Display>(r: impl IntoIterator<Item = T>) -> String {
    format!("{{{}}}", list(r))
}

pub(super) fn list<T: fmt::Display>(xs: impl IntoIterator<Item = T>) -> String {
    join(xs, ", ")
}

pub(super) fn join<T: fmt::Display>(xs: impl IntoIterator<Item = T>, sep: &str) -> String {
    use std::fmt::Write as _;
    let mut out = String::new();
    for (i, x) in xs.into_iter().enumerate() {
        if i > 0 {
            out.push_str(sep);
        }
        let _ = write!(out, "{x}");
    }
    out
}
