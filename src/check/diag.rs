//! Diagnostics: typed rule names and the `Diag` record.

use super::*;

named_enum! {
    /// The rule a diagnostic reports. `R-` rules are core.md §3 typing rules; `W-` rules are
    /// Core W well-formedness.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
    pub enum Rule {
        BoundSupply => "R-BoundSupply",
        AllocNoSuspend => "R-AllocNoSuspend",
        Bound => "R-Bound",
        Canonical => "R-Canonical",
        Conform => "R-Conform",
        DropRow => "R-DropRow",
        Edge => "R-Edge",
        Envelope => "R-Envelope",
        EnvelopeDecl => "R-Envelope-Decl",
        Dyn => "R-Dyn",
        Escape => "R-Escape",
        Store => "R-Store",
        HandOut => "R-HandOut",
        ContCapture => "R-ContCapture",
        FfiUnwind => "R-FFI-Unwind",
        Forget => "R-Forget",
        FrameAlloc => "R-FrameAlloc",
        GroundCharge => "R-GroundCharge",
        Home => "R-Home",
        Kinds => "R-Kinds",
        Linear => "R-Linear",
        Loan => "R-Loan",
        Migrate => "R-Migrate",
        NoMove => "R-NoMove",
        NoReentry => "R-NoReentry",
        OnAbort => "R-OnAbort",
        Owner => "R-Owner",
        RegionRef => "R-RegionRef",
        Residual => "R-Residual",
        UnusedCap => "R-UnusedCap",
        Spawn => "R-Spawn",
        SharedState => "R-SharedState",
        Par => "R-Par",
        Device => "R-Device",
        Held => "R-Held",
        Sys => "R-Sys",
        Path => "R-Path",
        Abort => "W-Abort",
        Arity => "W-Arity",
        Cap => "W-Cap",
        ClosureBorrow => "W-ClosureBorrow",
        Cont => "W-Cont",
        ExplicitDrop => "W-ExplicitDrop",
        FnValue => "W-FnValue",
        GuardMoved => "W-GuardMoved",
        Hole => "W-Hole",
        Move => "W-Move",
        Name => "W-Name",
        Root => "W-Root",
        Type => "W-Type",
        ShapeStable => "R-ShapeStable",
        Match => "W-Match",
        Exit => "W-Exit",
        TypeBound => "R-TypeBound",
        TypeArity => "W-TypeArity",
        IntLit => "R-IntLit",
        Convert => "R-Convert",
        PanicSite => "R-PanicSite",
        OverflowFact => "R-OverflowFact",
        EntryFact => "R-EntryFact",
        EnsureFact => "R-EnsureFact",
        Invariant => "R-Invariant",
        Init => "R-Init",
        UnsafeScope => "R-UnsafeScope",
        UnsafeOpaque => "R-UnsafeOpaque",
        AtomicOrd => "R-AtomicOrd",
        GenCheck => "R-GenCheck",
        Comptime => "R-Comptime",
        Const => "W-Const",
        Canon => "R-Canon",
        Override => "R-Override",
        Reflect => "R-Reflect",
        FieldLoop => "W-FieldLoop",
        Align => "W-Align",
        Link => "W-Link",
        Static => "W-Static",
        Export => "W-Export",
        ExportRoot => "R-ExportRoot",
        ExportType => "R-ExportType",
        ExportHandle => "R-ExportHandle",
    }
}

impl fmt::Display for Rule {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A secondary location or context line attached to a diagnostic.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Note {
    pub span: Span,
    pub msg: String,
    /// The message as a surface program's author reads it, where `msg` renamed would spell a
    /// type or capability as Core W does (W-Hole's facts); `None` reads `msg` there too.
    pub(super) surface: Option<String>,
}

impl Render for Note {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: note: {}", sm.at(self.span), self.message(sm))
    }
}

impl Note {
    /// The message as the program's author reads it (`syntax::rename`).
    pub fn message(&self, sm: &SourceMap) -> String {
        let msg = self.surface.as_ref().filter(|_| sm.surface());
        rename(sm, self.span, msg.unwrap_or(&self.msg)).into_owned()
    }
}

/// R-Edge, W-ExplicitDrop: the value found live and unguarded at an abort edge, which a guard
/// consuming it removes the failure for.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Unguarded {
    /// How diagnostics name it (`LocalInfo::label`): a variable, or `<…>`, `*p`, `self.f`.
    pub name: String,
    /// Whether it is a variable (a `let`, a parameter or a binder), the only kind of value a
    /// guard can name and consume.
    pub var: bool,
    pub ty: Ty,
}

/// One link of a diagnostic's causal chain (R-Bound): a failure, in the unit whose bound the
/// diagnostic reports, that required the missing component.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Link {
    pub span: Span,
    pub rule: Rule,
    pub msg: String,
    /// R-Edge, W-ExplicitDrop: the value a guard at `span` would cover (`Diag::unguarded`).
    pub unguarded: Option<Unguarded>,
}

impl Link {
    /// The message as the program's author reads it (`syntax::rename`).
    pub fn message(&self, sm: &SourceMap) -> String {
        rename(sm, self.span, &self.msg).into_owned()
    }
}

/// R-Migrate, R-Spawn: a capability parameter whose bound admits a migrating handler (it says
/// `migrates`, or a bare row atom took its effect's default), under which a suspension moves the
/// task, or a `cross` one, under which a task may start on another thread. In a private function
/// writing the atom without `migrates` (`Fs local`) excludes a migrating handler. In a `pub`
/// one whose atom took the opt-in from its effect's default (`default`), writing its opposite
/// (`Clock any`, `Fork local`) excludes the handler the refusal needs.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Admits {
    /// The function, as diagnostics name it.
    pub function: String,
    pub param: CapParam,
    /// The opt-in a `pub` function's atom took from its effect's default; `None` for a private
    /// function's `migrates`.
    pub default: Option<BoundOptIn>,
}

impl Admits {
    /// The parameter narrowed to exclude the handler. A private function's loses `migrates`: a
    /// bare atom (or one only `migrates` was written on) becomes `local`, which no default
    /// fills in again. A `pub` function's loses the default's opt-in and says its opposite
    /// (`any` for `migrates`, `local` for `cross`), keeping the rest of its bound.
    fn narrowed(&self) -> CapParam {
        let mut p = self.param.clone();
        let Some(o) = self.default else {
            p.bound.opt_in.retain(|o| *o != BoundOptIn::Migrates);
            if p.bound.span.is_none() || p.bound.is_empty() {
                p.bound = BoundDecl {
                    attrs: vec![BoundAttr::Local],
                    span: p.bound.span,
                    ..BoundDecl::default()
                };
            }
            return p;
        };
        // What a child may not take to another thread, its task may not hold on the way to one.
        (p.bound.opt_in).retain(|x| o == BoundOptIn::Migrates && *x != BoundOptIn::Migrates);
        let opposite = match o {
            BoundOptIn::Migrates => BoundAttr::Any,
            BoundOptIn::Cross => BoundAttr::Local,
        };
        if !p.bound.attrs.contains(&opposite) {
            p.bound.attrs.push(opposite);
        }
        p
    }
}

/// R-Bound at a call whose capability misses `shared` or `portable` because the callee holds
/// its token across a migration (R-Migrate): what admits it instead.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SupplyFix {
    /// The call, which `catch(|| …)` wraps when the token is a `Throw`'s (its handler is
    /// `shared` and its token portable).
    pub catch: Option<Span>,
    /// The handler serving the supplied capability, when a `with` in view installs it, and the
    /// effect it serves as diagnostics name it.
    pub handler: Option<(String, String)>,
}

/// The failure an R-Bound comes down to through supplied bounds (`supply_check`): a callee's
/// bound required a component because a callee of its own required it, and so on, down to a
/// failure that is no R-Bound. Its message names that failure alone; each call the chain passes
/// through is a note.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct BoundRoot {
    pub(super) rule: Rule,
    pub(super) span: Span,
    pub(super) msg: String,
    /// The component the failure requires, as the innermost bound names it (`` `Tasks: any` ``).
    pub(super) req: String,
    /// Per call the chain passes through, outermost first, a note at its capability argument:
    /// `` `Bounded::send` needs `Tasks: any` here ``.
    pub(super) hops: Vec<Note>,
    /// R-Migrate: the parameter whose bound admits the migrating handler (`Diag::admits`).
    pub(super) admits: Option<Box<Admits>>,
}

/// R-Bound at a `pub fn`'s parameter: the message around the parameter to declare, which a
/// `.w` file prints as `param.to_string()` and a surface program as its row atom.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Declare {
    pub before: String,
    pub param: CapParam,
    pub after: String,
    /// Declaring `param` keeps every verdict but this one (a `pub` default a caller relied on
    /// while the function was private, written out): a machine-applicable fix. Else the fix is a
    /// suggestion, since it narrows what callers may supply.
    pub applicable: bool,
}

impl Declare {
    /// The Core W message (`Diag::msg`).
    pub(super) fn core(&self) -> String {
        let p = self.param.to_string();
        format!("{}{p}{}", self.before, self.after)
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Diag {
    pub rule: Rule,
    pub span: Span,
    pub msg: String,
    /// Secondary locations and the instance context; not part of the primary line or of dedup.
    pub notes: Vec<Note>,
    /// Per failure reported here, the capability facts it needs (R-Bound); one with none is a
    /// body diagnostic.
    pub(super) blame: Vec<Blame>,
    pub(super) unguarded: Option<Unguarded>,
    /// R-Loan clause 9: an exclusive clause's S edge through an outer capability that adding
    /// `shared` to the handler's attributes removes (no exclusive borrow of `self` is live).
    pub(super) shared_clears: bool,
    /// The constraints behind an R-Bound, in the order the notes name them.
    pub(super) chain: Vec<Link>,
    pub(super) declare: Option<Box<Declare>>,
    /// W-FnValue, R-Escape: the written `fn` type whose rewrite to a boxed closure's type
    /// (`Box<dyn Fn(…)>`) removes the diagnostic, when there is one.
    pub(super) dyn_site: Option<Span>,
    /// A failure a `pub` default of an unpublished function causes (a package's `pub fn` with
    /// no committed entry yet, such as a private one made `pub`): if it survives inference it is
    /// reported at that function, declaring the default at its widest (`Driver::finish`).
    pub(super) relocate: Option<Box<Declare>>,
    /// For an R-Bound `supply_check` reports, the failure it comes down to through the
    /// supplied bounds of nested calls.
    pub(super) root: Option<Box<BoundRoot>>,
    /// The message as a surface program's author reads it, where it says more than `msg`
    /// renamed does (the row atom to add); `None` reads `msg` there too.
    pub(super) surface: Option<String>,
    /// W-Arity at a call: the message where the call is a method call `x.m(…)`
    /// (`SourceMap::method_call`), counting the arguments its parentheses hold, not the receiver.
    pub(super) method: Option<String>,
    /// R-UnusedCap: the unused capability parameter, which deleting removes the diagnostic.
    pub(super) unused: Option<(Span, String)>,
    /// R-Migrate, and an R-Bound it comes down to: the parameter whose bound admits the
    /// migrating handler, which a private function's row may narrow.
    pub(super) admits: Option<Box<Admits>>,
    /// R-Bound at a call, missing `shared` or `portable` for a token the callee holds across a
    /// migration: what admits the token instead.
    pub(super) supply: Option<Box<SupplyFix>>,
    /// The source rewrite the message names, built from the author's text when rendered.
    pub(super) rewrite: Option<Box<Rewrite>>,
    /// R-Loan, R-Store, R-Escape or R-ShapeStable that a type parameter's missing `owned`
    /// causes, a borrow held only inside values of it (`Checker::err_owned`): the parameter,
    /// to whose declaration `owned` is added (`Diag::owned_bound`).
    pub(super) owned: Option<Box<OwnedBound>>,
    /// R-Canon for a missing impl: the one to write, or what is written instead
    /// (`Diag::impl_help`).
    pub(super) missing_impl: Option<Box<MissingImpl>>,
    /// R-Canon that comes down to a trait nothing declares at these arguments: another with the
    /// same of a part of its expression, or fewer requirements below, is the one told
    /// (`drop_repeated_wants`).
    pub(super) lacks: Option<Box<(String, Vec<Ty>, usize)>>,
    /// R-EntryFact or R-OverflowFact at a site a parameter's entry value would discharge, in a
    /// private function declaring no entry facts: the `requires` to write on it
    /// (`Diag::fact_decl`).
    pub(super) fact_decl: Option<Box<FactDecl>>,
    /// Whether a check or an evaluation reported it (`stops_evaluation`).
    pub(super) stage: Stage,
}

/// A type parameter whose bound does not say `owned` (`Diag::owned`): its name, its
/// declaration as written, and whether its bound says `copy`, which admits `&U`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OwnedBound {
    pub(super) name: String,
    pub(super) decl: Span,
    pub(super) copy: bool,
}

/// An entry fact a private function may write (`Ctx::entry_requires`): the function, where its
/// header and its body begin, its last written `requires` atom if any, the atom as `requires`
/// writes it, and whether the function lies on a call cycle, where writing it may leave a
/// recursive call unproved, so it is offered as a suggestion.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct FactDecl {
    pub(super) function: String,
    pub(super) header: Span,
    pub(super) body: Span,
    pub(super) after: Option<Span>,
    pub(super) text: String,
    /// The atom's two sides (`Diag::equality_decl`).
    pub(super) sides: [FactTerm; 2],
    pub(super) recursive: bool,
}

/// What is written for want of an impl (`Diag::impl_help`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum MissingImpl {
    /// The impl of `of` for a struct or enum of the program's own package: the type as its
    /// module writes it, its type parameters, and why the derive does not apply to the instance
    /// (its `reflect` bound), if it does not.
    Written {
        of: StdTrait,
        ty: String,
        params: Vec<String>,
        underivable: Option<String>,
    },
    /// What is written where the type's impl is not the program's to give.
    Instead(&'static str),
}

/// A trait of std's whose missing impl a message writes: its name in Core W and in its module,
/// and its derive, empty where it has none.
pub(super) type StdTrait = [&'static str; 4];

/// `Debug` is the first.
pub(super) const STD_TRAITS: [StdTrait; 6] = [
    ["Debug__std__debug", "Debug", "std::debug", "DeriveDebug"],
    ["Display__std__string", "Display", "std::string", ""],
    ["Eq__std__cmp", "Eq", "std::cmp", "DeriveEq"],
    ["Ord__std__cmp", "Ord", "std::cmp", "DeriveOrd"],
    ["Hash__std__cmp", "Hash", "std::cmp", "DeriveHash"],
    ["Clone__std__clone", "Clone", "std::clone", "DeriveClone"],
];

/// What reported a diagnostic: a check, which leaves a `const` whose reach holds it without a
/// value, or a `const`'s evaluation, which a check of the reach does not wait for (R-Comptime
/// clause 2).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub(super) enum Stage {
    #[default]
    Check,
    Evaluation,
}

/// A rewrite of what the author wrote that removes a diagnostic (`Diag::rewrite`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum Rewrite {
    /// W-ExplicitDrop at the assignment `assign`, `place = value`, over a place whose old value
    /// needs a destroy: `replace(&mut place, value)` hands the old value back. `linear`: it
    /// must be consumed, not destroyed.
    Replace {
        assign: Span,
        place: Span,
        value: Span,
        linear: bool,
    },
    /// W-Type: an `&mut T` where `&T` is expected, reborrowed shared: `&*e`.
    Reborrow(Span),
    /// W-Type: a borrow `e` of an array where a view of its elements is expected (`to_mut`: an
    /// `&mut` one), viewed: `array_view(e)`, `array_view_mut(e)`; an `e` of `&mut` type viewed
    /// shared through its shared reborrow (`from_mut`). A Core W edit: the surface unsizes an
    /// array where a view is expected.
    View {
        at: Span,
        to_mut: bool,
        from_mut: bool,
    },
    /// W-Name at a call `call` of a retired byte built-in (decision 14974), whose one argument
    /// is `arg`: `bytes_new(n)` is `array_repeat(0u8, n)`, and `slice_bytes(s)` and
    /// `slice_bytes_mut(s)` are `s` itself, a view of `u8`s already.
    Retired { call: Span, arg: Span, repeat: bool },
    /// R-EntryFact, R-OverflowFact at operand `at`, `lhs -% rhs` (`lhs +% rhs` where `add`),
    /// which no fact follows since it may wrap (R-OverflowFact clause 2), while its trapping
    /// form `lhs - rhs` is a value of the fragment: `in_range` where the facts keep that form
    /// in range, so that it computes what `at` does, and `fixes` where it then also makes what
    /// was refused hold; `edit` where, besides, no `Panic` is in scope, so the written `-` is
    /// the proved form and adds no abort edge, which only then is the edit.
    Unwrap {
        at: Span,
        lhs: Span,
        rhs: Span,
        add: bool,
        in_range: bool,
        fixes: bool,
        edit: bool,
    },
    /// R-EntryFact at an operand no value facts name, which `test`, an identical copy over the
    /// same locals, was compared as before it, first in the condition of the `if` at `stmt`
    /// holding it, with nothing in the `if` writing those locals: bound by a `let` before the
    /// `if`, the test and each of `uses` (the operand among them) are the one local, and the
    /// test a fact about it.
    Bind {
        stmt: Span,
        test: Span,
        uses: Vec<Span>,
        /// Whether the test, then a fact, entails what was refused: only then does the edit
        /// remove the diagnostic, and is it machine-applicable.
        fixes: bool,
    },
    /// R-EntryFact at an argument `at` that is a call's result: the advice to bind it and test
    /// the local, `test` the entry fact with the local as `LOCAL_MARK`, which the author's text
    /// names by a name it never spells (`fresh_name`), as `Bind` names its local.
    Name { at: Span, test: Option<String> },
    /// R-ExportType at a `struct` or an `enum` (`of`) of the program's own that is not declared
    /// `export "C"`: a surface program is told the mark, with no edit.
    Export { of: &'static str, name: String },
}

/// Where an argument's local stands in `Rewrite::Name`'s test, until a name is chosen.
pub(super) const LOCAL_MARK: &str = "\u{4}";

/// A rewrite as `Diag::rewrite` gives it: its title, its edits, and whether they remove the
/// diagnostic (machine-applicable) rather than suggest.
pub type RewriteFix = (String, Vec<(Span, String)>, bool);

impl Diag {
    /// A diagnostic with no notes, blame or fix.
    pub(super) fn new(rule: Rule, span: Span, msg: String) -> Diag {
        Diag {
            rule,
            span,
            msg,
            notes: Vec::new(),
            blame: Vec::new(),
            unguarded: None,
            shared_clears: false,
            chain: Vec::new(),
            declare: None,
            dyn_site: None,
            relocate: None,
            root: None,
            surface: None,
            method: None,
            unused: None,
            admits: None,
            supply: None,
            rewrite: None,
            owned: None,
            missing_impl: None,
            lacks: None,
            fact_decl: None,
            stage: Stage::Check,
        }
    }

    /// Whether a `const` whose reach holds it is left without a value (R-Comptime clause 2): any
    /// check's diagnostic, a crossing of clause 8 included, and no evaluation's.
    pub fn stops_evaluation(&self) -> bool {
        self.stage == Stage::Check
    }

    pub fn unguarded(&self) -> Option<&Unguarded> {
        self.unguarded.as_ref()
    }

    /// R-Migrate, R-Spawn: the capability parameter whose written atom, narrowed to admit no
    /// migrating (or `cross`) handler, removes the refusal: its span, its new text as the
    /// program's author writes it, the function whose row it is in, and, for a `pub` function's
    /// atom that took the opt-in from its effect's default, which opt-in that was.
    pub fn narrow_migrates(
        &self,
        sm: &SourceMap,
    ) -> Option<(Span, String, String, Option<BoundOptIn>)> {
        let a = (self.admits.as_deref()).or_else(|| self.root.as_ref()?.admits.as_deref())?;
        let p = a.narrowed();
        let text = match sm.surface() {
            true => row_atom(sm, &p)?,
            false => p.to_string(),
        };
        Some((p.span, text, a.function.clone(), a.default))
    }

    /// R-Bound at a call missing `shared` for a token held across a migration (`SupplyFix`).
    pub fn supply_fix(&self) -> Option<&SupplyFix> {
        self.supply.as_deref()
    }

    /// The handler of the clause this diagnostic is in becomes acceptable here with `shared`.
    pub fn shared_clears(&self) -> bool {
        self.shared_clears
    }

    pub fn chain(&self) -> &[Link] {
        &self.chain
    }

    /// R-UnusedCap: the capability parameter (a Core W `c: E`, a surface row atom) whose
    /// deletion removes this diagnostic, and its effect.
    pub fn unused_cap(&self) -> Option<(Span, &str)> {
        self.unused.as_ref().map(|(at, effect)| (*at, &**effect))
    }

    /// The written `fn` type a `dyn` type would replace (`--format json`'s fix).
    pub fn dyn_site(&self) -> Option<Span> {
        self.dyn_site
    }

    /// Another failure this diagnostic reports, with its own cause `owned` (none: not a missing
    /// bound): the diagnostic keeps its cause only where the two are one parameter (one name:
    /// the failures of one report lie in one item), since one edit must remove every failure it
    /// reports.
    pub(super) fn merge_owned(&mut self, owned: Option<&(String, Span)>) {
        let same = |o: &OwnedBound| owned.is_some_and(|(n, _)| *n == o.name);
        if !self.owned.as_deref().is_some_and(same) {
            self.owned = None;
        }
    }

    /// The declaration of the type parameter `owned_bound` names, with its name: where one
    /// bound causes several diagnostics, `diagnostics::checked` notes them there.
    pub fn owned_decl(&self, sm: &SourceMap) -> Option<(Span, String)> {
        let (.., name, _) = self.owned_bound(sm)?;
        Some((self.owned.as_deref()?.decl, name))
    }

    /// The type parameter whose missing `owned` bound this diagnostic comes from: the empty
    /// span ending its declaration, the text adding the bound there (`: owned`, or ` + owned`
    /// after bounds already written, ` owned` in Core W), the parameter's name and its whole
    /// declaration as the author writes it after the edit (`T: copy + owned`). `None` where
    /// the author wrote no declaration of it to edit (a trait's `Self`).
    pub fn owned_bound(&self, sm: &SourceMap) -> Option<(Span, String, String, String)> {
        let OwnedBound { name, decl, .. } = self.owned.as_deref()?;
        let written = sm.slice(*decl)?;
        // `T`, or `T: …` with bounds already written; any other text is no declaration of it.
        let rest = written.strip_prefix(name.as_str())?;
        let text = if rest.is_empty() {
            ": owned"
        } else if !rest.trim_start().starts_with(':') {
            return None;
        } else if sm.surface() {
            " + owned"
        } else {
            " owned"
        };
        let end = Span {
            lo: decl.hi,
            ..*decl
        };
        Some((
            end,
            text.to_string(),
            name.clone(),
            format!("{written}{text}"),
        ))
    }

    /// R-EntryFact or R-OverflowFact a parameter's entry value would discharge (`FactDecl`):
    /// where the atom goes in the function's header as written (after its last `requires` atom,
    /// else before its `ensures` or `where`, else before its body), the atom and the function as
    /// the author writes them, whether it extends a written `requires`, and whether the function
    /// lies on a call cycle.
    pub fn fact_decl(&self, sm: &SourceMap) -> Option<(Span, String, String, bool, bool)> {
        self.written_decl(sm, &self.fact_decl.as_deref()?.text)
    }

    /// `fact_decl`, its atom asking for the equality of its two sides, a constant on the right.
    pub fn equality_decl(&self, sm: &SourceMap) -> Option<(Span, String, String, bool, bool)> {
        let [a, b] = &self.fact_decl.as_deref()?.sides;
        let (lhs, rhs) = if b.path.is_empty() { (a, b) } else { (b, a) };
        let equal = Require {
            lhs: lhs.clone(),
            op: FactOp::Eq,
            rhs: rhs.clone(),
            span: Span::default(),
        };
        self.written_decl(sm, &crate::print::require_text(&equal))
    }

    fn written_decl(
        &self,
        sm: &SourceMap,
        atom: &str,
    ) -> Option<(Span, String, String, bool, bool)> {
        let d = self.fact_decl.as_deref()?;
        let atom = rename(sm, self.span, atom).into_owned();
        let function = rename(sm, self.span, &format!("`{}`", d.function)).into_owned();
        if let Some(after) = d.after {
            sm.slice(after).filter(|t| !t.is_empty())?;
            let end = Span {
                lo: after.hi,
                ..after
            };
            return Some((end, atom, function, true, d.recursive));
        }
        let text = sm.text(d.body.file)?;
        let (lo, hi) = (sm.offset(d.header) as usize, sm.offset(d.body) as usize);
        let head = text.get(lo..hi)?;
        let word = |kw: &str| {
            (head.match_indices(kw)).map(|(i, _)| i).find(|&i| {
                let ident = |c: Option<char>| c.is_some_and(|c| c.is_alphanumeric() || c == '_');
                !ident(head[..i].chars().next_back()) && !ident(head[i + kw.len()..].chars().next())
            })
        };
        let at = (["ensures", "where"].into_iter())
            .filter_map(word)
            .min()
            .map_or(hi, |k| lo + k);
        let span = Span {
            file: d.body.file,
            item: ItemId::FILE,
            lo: at as u32,
            hi: at as u32,
        };
        Some((span, atom, function, false, d.recursive))
    }

    /// R-Canon for want of an impl (`MissingImpl`), in a surface program: of a struct or enum of
    /// the program's own package the impl to write beside its declaration, its derive where
    /// every field has the trait, else by hand; `Display` has no derive.
    pub fn impl_help(&self, sm: &SourceMap) -> Option<String> {
        let m = self.missing_impl.as_deref().filter(|_| sm.surface())?;
        let ([_, tr, module, derive], t, params, underivable) = match m {
            MissingImpl::Written {
                of,
                ty,
                params,
                underivable,
            } => (of, ty, params, underivable),
            MissingImpl::Instead(what) => return Some((*what).to_string()),
        };
        let (generics, args) = match params.is_empty() {
            true => (String::new(), String::new()),
            false => (
                format!(
                    "<{}>",
                    (params.iter().map(|p| format!("{p}: {tr}")))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                format!("<{}>", params.join(", ")),
            ),
        };
        let head = format!("impl{generics} {tr} for {t}{args}");
        Some(match underivable {
            _ if derive.is_empty() => format!(
                "`{tr}` has no derive: write `{head} {{ fn fmt(&self) with Fmt {{ … }} }}` beside `{t}`'s declaration, with `use {module}::{{{tr}, Fmt}};`"
            ),
            None => format!(
                "write `{head} = {derive};` beside `{t}`'s declaration, with `use {module}::{{{tr}, {derive}}};`"
            ),
            Some(why) => {
                let (method, fmt) = match *tr {
                    "Debug" => (
                        "fn debug(&self) with Fmt { … }",
                        " and `use std::string::{Fmt};`",
                    ),
                    _ => ("…", ""),
                };
                format!(
                    "`{derive}` does not apply to `{t}`: {}; write `{head} {{ {method} }}` by hand, with `use {module}::{{{tr}}};`{fmt}",
                    rename(sm, self.span, why)
                )
            }
        })
    }

    /// The capability parameter this diagnostic says to declare, and the text declaring it as
    /// the program's author writes it (a surface row atom, else Core W), with whether that edit
    /// keeps every other verdict.
    pub fn declaration(&self, sm: &SourceMap) -> Option<(Span, String, bool)> {
        let d = self.declare.as_deref()?;
        let text = match sm.surface() {
            true => row_atom(sm, &d.param)?,
            false => d.param.to_string(),
        };
        Some((d.param.span, text, d.applicable))
    }

    /// The message as the program's author reads it: in an elaborated program, items by their
    /// surface paths and a bound to declare as a row atom (surface.md §12); with the cause a
    /// type parameter's missing `owned` gives it after what was refused (`owned_bound`).
    pub fn message(&self, sm: &SourceMap) -> String {
        let surface = (self.declare.as_deref())
            .filter(|_| sm.surface())
            .and_then(|d| Some((d, row_atom(sm, &d.param)?)));
        let msg = match surface {
            Some((d, atom)) => {
                let (before, after) = (
                    rename(sm, self.span, &d.before),
                    rename(sm, self.span, &d.after),
                );
                format!("{before}with {atom}{after}")
            }
            None => {
                let method = self.method.as_ref().filter(|_| sm.method_call(self.span));
                let msg = method.or(self.surface.as_ref().filter(|_| sm.surface()));
                let msg = rename(sm, self.span, msg.unwrap_or(&self.msg));
                match self.rewritten(sm) {
                    Some(r) => format!("{msg}{}", r.hint),
                    None => msg.into_owned(),
                }
            }
        };
        match self.owned_bound(sm) {
            Some((.., name, _)) => {
                let copy = self.owned.as_ref().is_some_and(|o| o.copy);
                let aside = if copy { " (`copy` admits `&U`)" } else { "" };
                format!(
                    "{msg}; a value of type parameter `{name}` counts as holding a borrow unless its bound says `owned`{aside}: declare `{name}: owned` (no borrow inside it, as Rust's `T: 'static`)"
                )
            }
            None => msg,
        }
    }

    /// The rewrite this diagnostic names, in the author's text: its title, the edits making it,
    /// which preserve behaviour (design §9), and whether they remove the diagnostic
    /// (machine-applicable) or are a suggestion; `None` where the author's text is not the
    /// shape the rewrite needs or no edit makes it.
    pub fn rewrite(&self, sm: &SourceMap) -> Option<RewriteFix> {
        if let Some(Rewrite::Export { of, name }) = self.rewrite.as_deref() {
            let title =
                format!("declare it `export \"C\" {of} {name}`, and C has a `{name}` by a handle");
            return sm.surface().then_some((title, Vec::new(), false));
        }
        let r = self.rewritten(sm)?;
        (!r.edits.is_empty()).then_some((r.title, r.edits, r.machine))
    }

    fn rewritten(&self, sm: &SourceMap) -> Option<Rewritten> {
        match *self.rewrite.as_deref()? {
            Rewrite::Export { .. } => None,
            Rewrite::Replace {
                assign,
                place,
                value,
                linear,
            } => {
                let (p, v) = (sm.slice(place)?, sm.slice(value)?);
                let old = format!("`let old = replace(&mut {p}, {v});");
                let hint = match linear {
                    true => format!(": take the old value out, {old}`, and consume it"),
                    false => {
                        format!(": take the old value out and destroy it, {old} destroy old;`")
                    }
                };
                Some(Rewritten::one(assign, None, hint))
            }
            Rewrite::Reborrow(at) => {
                // `&*` binds looser than any expression of `&mut` type but a written `&mut x`.
                let e = sm.slice(at)?;
                let shared = match e.strip_prefix("&mut ") {
                    Some(place) => format!("&{}", place.trim_start()),
                    None => format!("&*{e}"),
                };
                let hint = format!("; reborrow it shared: `{shared}`");
                Some(Rewritten::one(at, Some(shared), hint))
            }
            Rewrite::View {
                at,
                to_mut,
                from_mut,
            } => {
                let e = sm.slice(at)?;
                let view = match (to_mut, from_mut, e.strip_prefix("&mut ")) {
                    (true, ..) => format!("array_view_mut({e})"),
                    (false, true, Some(place)) => format!("array_view(&{})", place.trim_start()),
                    (false, true, None) => format!("array_view(&*{e})"),
                    (false, false, _) => format!("array_view({e})"),
                };
                let hint = format!("; view its elements: `{view}`");
                Some(Rewritten::one(at, (!sm.surface()).then_some(view), hint))
            }
            Rewrite::Retired { call, arg, repeat } => {
                let a = sm.slice(arg)?;
                let text = match repeat {
                    true => format!("array_repeat(0u8, {a})"),
                    false => a.to_string(),
                };
                let hint = format!(": write `{text}`");
                Some(Rewritten::one(call, (!sm.surface()).then_some(text), hint))
            }
            Rewrite::Unwrap {
                at,
                lhs,
                rhs,
                add,
                in_range,
                fixes,
                edit,
            } => {
                let (wrap, op) = if add { ("+%", "+") } else { ("-%", "-") };
                // The operator alone is replaced, whatever its operands' parentheses.
                let gap = Span {
                    lo: lhs.hi,
                    hi: rhs.lo,
                    ..lhs
                };
                let (between, written) = (sm.slice(gap)?, sm.slice(at)?);
                let gap_text =
                    (between.matches(wrap).count() == 1).then(|| between.replacen(wrap, op, 1));
                let (a, b) = (lhs.hi.checked_sub(at.lo)?, rhs.lo.checked_sub(at.lo)?);
                // Core W has no `-`: its proved form is the built-in's call.
                let (form, replace) = match (sm.surface(), &gap_text) {
                    (true, Some(g)) => (
                        one_line(&format!(
                            "{}{g}{}",
                            written.get(..a as usize)?,
                            written.get(b as usize..)?
                        )),
                        Some((gap, g.clone())),
                    ),
                    (true, None) => (one_line(written).replacen(wrap, op, 1), None),
                    (false, _) => {
                        let proved = if add { "add_proved" } else { "sub_proved" };
                        let (l, r) = (one_line(sm.slice(lhs)?), one_line(sm.slice(rhs)?));
                        let call = format!("{proved}({l}, {r})");
                        // A Core W operation's text starts at its left operand's, inside any
                        // parentheses around it: replaced, it would leave one unmatched.
                        let edit = balanced(written).then(|| (at, call.clone()));
                        (call, edit)
                    }
                };
                let written = match balanced(written) {
                    true => one_line(written),
                    false => format!(
                        "{} {wrap} {}",
                        one_line(sm.slice(lhs)?),
                        one_line(sm.slice(rhs)?)
                    ),
                };
                // Inside `wrapping { … }` the surface's `-` wraps too: no form there is followed.
                let wrapping = sm.surface() && sm.in_wrapping(at);
                let hint = if wrapping {
                    format!(
                        "; `{written}` may wrap, so no fact follows it, and inside `wrapping {{ … }}` `{op}` wraps as well: compute it before the block, bound by `let` (`{form}` where the facts keep it in range), and use that local"
                    )
                } else if fixes {
                    format!(
                        "; `{written}` may wrap, so no fact follows it, but the facts here keep `{form}` in range, which they follow: write `{form}`, which computes the same"
                    )
                } else if in_range {
                    format!(
                        "; `{written}` may wrap, so no fact follows it, but the facts here keep `{form}` in range, which they follow: write `{form}`, then establish the rest with a dominating `if`"
                    )
                } else {
                    format!(
                        "; `{written}` may wrap, so no fact follows it: the facts follow `{form}` where they keep it in range, which they do not here; establish that with a dominating `if` and write `{form}`"
                    )
                };
                let edits = match replace {
                    Some(e) if edit && !wrapping => vec![e],
                    _ => Vec::new(),
                };
                Some(Rewritten {
                    title: format!("write `{form}`"),
                    edits,
                    hint,
                    machine: true,
                })
            }
            Rewrite::Bind {
                stmt,
                test,
                ref uses,
                fixes,
            } => {
                let tested = one_line(sm.slice(test)?);
                let edits = bind_edits(sm, (stmt, test), uses, &tested);
                let hint = match (&edits, fixes) {
                    (Some((name, _)), true) => format!(
                        "; the test of `{tested}` above names no fact either: bind it before the `if`, `let {name} = {tested};`, then test and use `{name}`"
                    ),
                    (Some((name, _)), false) => format!(
                        "; the test of `{tested}` above names no fact either: bound before the `if` (`let {name} = {tested};`, then test and use `{name}`) it would, though not one that proves what is asked here"
                    ),
                    (None, _) => format!(
                        "; a test of `{tested}` itself names no fact: bind it with `let` before the test, then test and use that local"
                    ),
                };
                let (title, edits) = match edits {
                    Some((name, edits)) => (
                        format!("bind `{tested}` as `{name}` before the `if`"),
                        edits,
                    ),
                    None => (String::new(), Vec::new()),
                };
                Some(Rewritten {
                    title,
                    edits,
                    hint,
                    machine: fixes,
                })
            }
            Rewrite::Name { at, ref test } => {
                let name = sm.text(at.file).and_then(fresh_name);
                let name = name.as_deref().unwrap_or("i");
                let test = match test {
                    Some(t) => t.replace(LOCAL_MARK, name),
                    None => format!("{name} < …"),
                };
                Some(Rewritten {
                    title: String::new(),
                    edits: Vec::new(),
                    hint: format!(
                        ": bind it with `let` and test that local before the call (`let {name} = …;`, then `if {test}`), so the test is the fact; establish it with a dominating `if`, or call a checked form"
                    ),
                    machine: false,
                })
            }
        }
    }
}

/// A `Rewrite` in the author's text.
struct Rewritten {
    title: String,
    /// The replacements making it, where edits do.
    edits: Vec<(Span, String)>,
    /// What the message adds, naming the rewrite.
    hint: String,
    /// Whether the edits remove the diagnostic: else they are a suggestion.
    machine: bool,
}

impl Rewritten {
    /// The rewrite replacing `at` with `edit`, titled by it.
    fn one(at: Span, edit: Option<String>, hint: String) -> Rewritten {
        Rewritten {
            title: edit
                .as_ref()
                .map_or_else(String::new, |e| format!("write `{e}`")),
            edits: edit.map(|e| vec![(at, e)]).unwrap_or_default(),
            hint,
            machine: true,
        }
    }
}

/// `s` on one line, its runs of whitespace one space.
fn one_line(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `Rewrite::Bind`'s edits, with the name it binds: `let name = tested;` inserted before the
/// `if` at `stmt`, and the name in place of `test` and each of `uses`. Only where the `if`
/// starts a statement (after `{`, `;` or `}`, comment lines aside), so a `let` can stand before
/// it, and its condition starts with `test`, which it therefore evaluates first; the name is
/// one the file never spells, so it shadows nothing.
fn bind_edits(
    sm: &SourceMap,
    (stmt, test): (Span, Span),
    uses: &[Span],
    tested: &str,
) -> Option<(String, Vec<(Span, String)>)> {
    let text = sm.text(stmt.file)?;
    let start = sm.offset(stmt) as usize;
    // `if`, white space, then the test: the condition evaluates it first.
    let head = text.get(start..sm.offset(test) as usize)?;
    if !(head.strip_prefix("if"))
        .is_some_and(|w| w.starts_with(char::is_whitespace) && w.trim().is_empty())
    {
        return None;
    }
    let mut before = text.get(..start)?.trim_end();
    while let Some((head, last)) = before.rsplit_once('\n')
        && last.trim_start().starts_with("//")
    {
        before = head.trim_end();
    }
    if !(before.is_empty() || before.ends_with(['{', ';', '}'])) {
        return None;
    }
    let name = fresh_name(text)?;
    // On a line of its own where the `if` starts one, indented as it is.
    let line = &text[text[..start].rfind('\n').map_or(0, |i| i + 1)..start];
    let sep = match line.trim().is_empty() {
        true => format!("\n{line}"),
        false => " ".to_string(),
    };
    let here = Span {
        hi: stmt.lo,
        ..stmt
    };
    let mut edits = vec![
        (here, format!("let {name} = {tested};{sep}")),
        (test, name.clone()),
    ];
    edits.extend(uses.iter().map(|&u| (u, name.clone())));
    Some((name, edits))
}

/// A local's name the file `text` never spells as a word, so a `let` of it shadows nothing.
fn fresh_name(text: &str) -> Option<String> {
    let spelled =
        |w: &str| (text.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))).any(|x| x == w);
    (["i", "j", "at", "ix", "idx"].into_iter().map(String::from))
        .chain((1..100).map(|n| format!("idx{n}")))
        .find(|n| !spelled(n))
}

/// Whether `s`'s parentheses match: none closes before it opens, and as many close as open.
fn balanced(s: &str) -> bool {
    let mut depth = 0i32;
    for c in s.chars() {
        depth += match c {
            '(' => 1,
            ')' => -1,
            _ => 0,
        };
        if depth < 0 {
            return false;
        }
    }
    depth == 0
}

/// `p` as its row atom: the written atom up to its bound, then the bound as Core W prints it,
/// whose syntax rows share (surface.md §3).
fn row_atom(sm: &SourceMap, p: &CapParam) -> Option<String> {
    let written = sm.slice(p.span)?;
    let head = match p.bound.span.and_then(|b| sm.slice(b)) {
        Some(b) => written.strip_suffix(b)?,
        None => written,
    };
    Some(format!("{}{}", head.trim_end(), p.bound))
}

/// The primary line only; notes are rendered separately (`Note`'s `Render`).
impl Render for Diag {
    fn render(&self, sm: &SourceMap, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}: error[{}]: {}",
            sm.at(self.span),
            self.rule,
            self.message(sm)
        )
    }
}
