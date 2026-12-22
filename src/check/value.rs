//! The records between the walk and the judgements: what checking an expression yields
//! (`ExprInfo`), the paths a condition leaves on (`Cond`, `Branches`), a built-in's operands
//! (`Operands`) and its call (`BuiltinSite`), and joined path values (`ValueJoin`). Plain data:
//! the walk builds them, judgements read them.

use super::*;

/// What checking an expression yields.
pub(super) struct ExprInfo {
    pub(super) ty: Ty,
    pub(super) eff: Eff,
    /// Locals whose storage the value may borrow (R-Escape); empty unless `ty` can hold a
    /// borrow. A handler's `self` pseudo-local here marks a borrow of its state (R-Loan).
    pub(super) origins: BTreeSet<usize>,
    /// The summary of the closure the value is, when it is known (W-FnValue).
    pub(super) closure: Option<Rc<ClosureSig>>,
    /// Ghost `get` atoms of the callbacks a struct value stores (R-RegionRef).
    pub(super) value_gets: BTreeSet<String>,
    /// Whose continuations the value holds (R-ContCapture, owners); foreign unless known.
    pub(super) owner: Owner,
    /// When the value is a condition this check splits, the paths it leaves on (`Cond`).
    pub(super) cond: Option<Cond>,
    /// When the value is a call's result that is the element loan it lends (`element_loan`),
    /// that loan, the place itself, which `result_loan` refines nothing below.
    pub(super) lent: Option<usize>,
    /// When the value is a pointer `slice_ptr` took from a view reached through `&mut`, kept
    /// by offsets, tags, block tails and unwritten locals: it names slots whose
    /// storage was charged for its elements where the view was made (R-TypeBound clause 10).
    pub(super) exposed: bool,
}

/// The paths a condition leaves on (research/run-order.md §4.1, `Cond`): a comparison's, each
/// with what it tested assumed where it tested it, and those of `&&`, `||` and `!` as the
/// surface writes them, `if`s whose branches are conditions or `bool` literals, each branch's
/// own (decision 730). Code on a path changes what its facts name as it runs, so no fact is
/// read after code that may write it.
pub(super) enum Cond {
    /// A comparison, on the path it ends on: what holds when it is true, and when it is false.
    Tested(factstate::Atom, factstate::Atom),
    /// Paths of their own.
    Split(Box<Branches>),
}

/// A built-in's value operands (`Checker::check_operands`): each one's info, its effects moved
/// into `eff`, and the type it was expected to have.
pub(super) struct Operands {
    pub(super) infos: Vec<ExprInfo>,
    pub(super) exps: Vec<Option<Ty>>,
    pub(super) eff: Eff,
}

pub(super) struct Branches {
    pub(super) when_true: Flow,
    pub(super) when_false: Flow,
}

impl Cond {
    /// The two paths, a comparison's taken off `flow`, the path it ends on.
    pub(super) fn split(self, flow: Flow) -> Branches {
        match self {
            Cond::Tested(t, f) => {
                let mut when_true = flow.clone();
                let mut when_false = flow;
                when_true.facts.assume(t);
                when_false.facts.assume(f);
                Branches {
                    when_true,
                    when_false,
                }
            }
            Cond::Split(b) => *b,
        }
    }
}

impl ExprInfo {
    pub(super) fn new(ty: Ty, eff: Eff) -> Self {
        let owner = if ty == Ty::Never {
            Owner::Fresh
        } else {
            Owner::Foreign
        };
        ExprInfo {
            ty,
            eff,
            origins: BTreeSet::new(),
            closure: None,
            value_gets: BTreeSet::new(),
            owner,
            cond: None,
            lent: None,
            exposed: false,
        }
    }
    /// A value with no effect.
    pub(super) fn of(ty: Ty) -> Self {
        Self::new(ty, Eff::default())
    }
    pub(super) fn with_origins(mut self, origins: BTreeSet<usize>) -> Self {
        self.origins = origins;
        self
    }
    pub(super) fn with_lent(mut self, lent: Option<usize>) -> Self {
        self.lent = lent;
        self
    }
    pub(super) fn with_owner(mut self, owner: Owner) -> Self {
        self.owner = owner;
        self
    }
}

/// The value of an expression whose paths join (`if` branches, `match` arms, a `loop`'s
/// `break`s): what all of them do, their one type, and what any of them borrows, stores and
/// owns. A path whose value is `!` adds no owner.
pub(super) struct ValueJoin {
    pub(super) eff: Eff,
    pub(super) ty: Option<Ty>,
    pub(super) origins: BTreeSet<usize>,
    pub(super) value_gets: BTreeSet<String>,
    pub(super) owner: Option<Owner>,
}

impl ValueJoin {
    pub(super) fn new(eff: Eff) -> Self {
        ValueJoin {
            eff,
            ty: None,
            origins: BTreeSet::new(),
            value_gets: BTreeSet::new(),
            owner: None,
        }
    }

    pub(super) fn finish(self) -> ExprInfo {
        ExprInfo {
            ty: self.ty.unwrap_or(Ty::Never),
            eff: self.eff,
            origins: self.origins,
            closure: None,
            value_gets: self.value_gets,
            owner: self.owner.unwrap_or(Owner::Fresh),
            cond: None,
            lent: None,
            exposed: false,
        }
    }
}
/// A call of a built-in: what each per-built-in checker reads of it.
#[derive(Clone, Copy)]
pub(super) struct BuiltinSite<'a> {
    pub(super) name: Builtin,
    pub(super) targs: &'a [(Ty, Span)],
    pub(super) caps: &'a [CapArg],
    pub(super) args: &'a [Expr],
    pub(super) span: Span,
    pub(super) expected: Option<&'a Ty>,
    /// The call's node, where a trapping site's entailment is recorded (`note_entailed`).
    pub(super) id: Option<ExprId>,
}

impl ExprInfo {
    /// The paths branch `b` of an `if` leaves on as a condition, ending on `flow` with value
    /// `info`: its value's own (`Cond`), a bare `true` or `false`'s, on a path that has ended
    /// that path on both, and for any other `Bool` its end, either way; `None` when the branch
    /// is no `Bool`.
    pub(super) fn paths(&mut self, flow: &Flow, b: &Block) -> Option<Branches> {
        if let Some(own) = self.cond.take() {
            return Some(own.split(flow.clone()));
        }
        // Code on it is checked as code after a `return` is: in the state the path ended in.
        let ended = || Flow {
            dead: true,
            ..flow.clone()
        };
        let either = || Branches {
            when_true: flow.clone(),
            when_false: flow.clone(),
        };
        if flow.dead {
            return Some(either());
        }
        match b.tail.as_ref().map(|t| &t.kind) {
            Some(&ExprKind::Bool(v)) => Some(match v {
                true => Branches {
                    when_true: flow.clone(),
                    when_false: ended(),
                },
                false => Branches {
                    when_true: ended(),
                    when_false: flow.clone(),
                },
            }),
            _ => (self.ty == Ty::Bool).then(either),
        }
    }
}
