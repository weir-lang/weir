//! What destroying a value does, as data: its drop row (`DropRow`, R-DropRow), the glue it
//! runs (`Glue`, `GlueChecked`), and where its capabilities come from (`Supply`, `GlueCap`,
//! `NoCap`, `Blame`). The walks that build rows are `drops`'.

use super::*;

/// What destroying a value of a type may do (R-DropRow), with `get⟨home⟩` and `free⟨home⟩`
/// left symbolic.
#[derive(Clone, Default)]
pub(super) struct DropRow<'p> {
    pub(super) atoms: BTreeSet<EffAtom>,
    pub(super) gets: BTreeSet<String>,
    /// Regions whose storage drop glue writes through handles in the value (R-Spawn).
    pub(super) puts: BTreeSet<Storage>,
    /// Regions whose storage owned boxes reclaim.
    pub(super) frees: BTreeSet<String>,
    /// Structs whose own `drop` runs, outermost first.
    pub(super) glue: Vec<Glue<'p>>,
    /// Abstract type parameters whose values are destroyed here.
    pub(super) params: BTreeSet<String>,
    /// A `dyn` box or a value of the answer type `R` is destroyed here, whose type names
    /// nothing of what its release runs (R-Unseen): it may see every borrow the value holds.
    pub(super) unseen: bool,
}

/// One struct's `drop` a destruction runs: the region its `home` is (`None` for a struct
/// that names no `home`), and its instantiated type arguments.
#[derive(Clone)]
pub(super) struct Glue<'p> {
    pub(super) s: &'p StructDecl,
    pub(super) home: Option<TyName>,
    pub(super) args: Vec<Ty>,
}

impl Glue<'_> {
    /// `home` mapped to the region it is in this instance, every other region kept.
    pub(super) fn region(&self, r: &str) -> String {
        match &self.home {
            Some(h) if r == HOME => h.to_string(),
            _ => r.to_string(),
        }
    }
}

/// A glue instance a destruction checked the destroyed arguments of (`glue_instance`): its
/// struct, `home` and arguments, and the capabilities supplied to it by uid.
pub(super) type GlueChecked<'p> = (&'p str, Option<String>, Vec<Ty>, Vec<usize>);

/// Where a destruction takes its capabilities (R-DropRow clause 9): at a site, the written
/// `destroy[caps]` in order, then the innermost in scope; or a pool handed to code that
/// destroys a value at a type parameter (R-TypeBound clause 6), which that code may take in
/// any order.
#[derive(Clone, Copy)]
pub(super) enum Supply<'c> {
    Site(&'c [CapInfo]),
    Pool(&'c [CapInfo]),
}

/// How a supply check reports what it does not find: `rule` at `at`, naming the destruction
/// `what` and the supply `by` (`None` at a site, where the capabilities in scope supply it).
#[derive(Clone, Copy)]
pub(super) struct Blame<'a> {
    pub(super) rule: Rule,
    pub(super) at: Span,
    pub(super) what: &'a str,
    pub(super) by: Option<&'a str>,
}

impl Blame<'_> {
    /// Glue `g` needs `eff`, which the supply lacks; at a site, with the row atom a surface
    /// program adds (`Diag::surface`).
    pub(super) fn glue_missing(&self, g: &str, eff: &str) -> (String, Option<String>) {
        let what = self.what;
        let needs = format!("{what} runs the drop glue of `{g}`, which needs `{eff}`");
        match self.by {
            Some(by) => (format!("{needs}, which {by} does not supply"), None),
            None => (
                format!("{needs}, and no `{eff}` capability is in scope"),
                Some(format!(
                    "{needs}, and no `{eff}` is in scope: add `{eff}` to the row"
                )),
            ),
        }
    }

    /// Reclaiming storage in region `r` needs a `Free` serving it, which the supply lacks; at
    /// a site, with the row atom a surface program adds (an `Alloc` includes `Free`).
    pub(super) fn free_missing(&self, r: &str) -> (String, Option<String>) {
        let what = self.what;
        match self.by {
            Some(by) => (
                format!("{what} frees storage in region `{r}`, which {by} does not supply"),
                None,
            ),
            None => {
                let (frees, atom) = match r {
                    AMBIENT => ("frees its storage".to_string(), "Free".to_string()),
                    r => (
                        format!("frees its storage in region `{r}`"),
                        format!("Free in {r}"),
                    ),
                };
                (
                    format!(
                        "{what} frees storage in region `{r}`, and no `Free` capability serving `{r}` is in scope"
                    ),
                    Some(format!(
                        "{what} {frees}, which needs a `Free` capability, and none is in scope: add `{atom}` to the row (an `Alloc` includes it)"
                    )),
                )
            }
        }
    }
}

/// Where a glue capability parameter resolves (`Checker::glue_cap`): a capability of the
/// supply, or the `free` of the owner of the region it serves.
pub(super) enum GlueCap<'c> {
    Cap(&'c CapInfo),
    Owner(String),
}

/// Why it resolves to none: no capability of its instance serves it (the instance), or a
/// pool's capability serving its region is its instance only up to regions, which the code
/// handed the pool may take for it, as the run time cannot tell regions apart (decision 265).
pub(super) enum NoCap<'c> {
    Missing(String),
    Ambiguous(&'c CapInfo, String),
}

impl<'p> DropRow<'p> {
    pub(super) fn join(&mut self, o: DropRow<'p>) {
        self.atoms.extend(o.atoms);
        self.gets.extend(o.gets);
        self.puts.extend(o.puts);
        self.frees.extend(o.frees);
        for g in o.glue {
            if !self
                .glue
                .iter()
                .any(|x| std::ptr::eq(x.s, g.s) && x.home == g.home && x.args == g.args)
            {
                self.glue.push(g);
            }
        }
        self.params.extend(o.params);
        self.unseen |= o.unseen;
    }
}
