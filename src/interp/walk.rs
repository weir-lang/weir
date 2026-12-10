//! Where control is in a run, for the control-conformance oracle (`crate::conform`): the point
//! of each activation (`Site`, `Sites`), carried down a stack frame by frame (`Crossing`), and the
//! run-order edges a walked run records.

use super::{Closure, ContState, Id, K, M};
use crate::conform::{Edge, Node, Point};
use crate::syntax::{Block, Expr, Span};

/// A point of an activation, as the run-order graph names it (`crate::conform::Point`): an
/// expression's transfer of control, a block's end, or a `match` arm's end.
#[derive(Clone, Copy)]
pub(super) enum Site<'p> {
    At(&'p Expr),
    End(&'p Block),
    ArmEnd(&'p Expr),
}

impl<'p> Site<'p> {
    pub(super) fn point(self) -> (Point, Span) {
        match self {
            Site::At(e) => (Point::At(e.id), e.span),
            Site::End(b) => (Point::End(b.id), b.end),
            Site::ArmEnd(e) => (Point::ArmEnd(e.id), e.span),
        }
    }

    pub(super) fn expr(self) -> Option<&'p Expr> {
        match self {
            Site::At(e) => Some(e),
            Site::End(_) | Site::ArmEnd(_) => None,
        }
    }

    /// Where block `b`'s value is produced: its tail, or its end.
    pub(super) fn value_of(b: &'p Block) -> Self {
        b.tail.as_deref().map_or(Site::End(b), Site::At)
    }
}

/// Where a walk down the frame stack is: the point of the activation it is in (`None` where
/// the run cannot name it); per `with` body it has left, the point it left that body's
/// activation at; whether it came out of a body a clause resumed; and the instances whose
/// inline clauses it left that way. A resumed body runs above the clause or `finally` that
/// resumed it, but in its `with`'s activation, which the code under that clause takes up again
/// there. What a clause run on its perform site aborts with itself leaves from the perform, as
/// the check charges its escapes there (`CapInfo::escapes`); what a body it resumed aborts with
/// leaves its `with` at the `with`, where the check charges a resumed body's edges.
#[derive(Clone, Default)]
pub(super) struct Sites<'p> {
    at: Option<Site<'p>>,
    bodies: Vec<(Id, Option<Site<'p>>)>,
    resumed: bool,
    escaped: Vec<Id>,
}

/// What passing one frame does to `Sites`.
pub(super) enum Crossing<'p> {
    Inside,
    /// An activation's bottom frame, entered from this point of the code under it.
    To(Option<Site<'p>>),
    /// A `resume`'s frame, at this point of the clause or `finally` that resumed a body.
    ResumeRet(Option<Site<'p>>),
    /// The bottom of a clause of instance `inst` run inline, entered from point `at`.
    Clause {
        inst: Id,
        at: Option<Site<'p>>,
    },
    /// The bottom of instance `.0`'s suspending clause or `finally`: the code under it is the
    /// `with`'s, at the point a body of it was left at, or at the `with` (`.1`).
    Resumed(Id, Option<Site<'p>>),
    /// The delimiter of instance `.0`'s `with` body.
    Body(Id),
    /// Below instance `.0`'s `with` (`.1`).
    Outer(Id, Option<Site<'p>>),
}

impl<'p> Sites<'p> {
    pub(super) fn at(e: Option<&'p Expr>) -> Self {
        Sites::from_point(e.map(Site::At))
    }

    /// Control at point `top`, with nothing crossed yet.
    pub(super) fn from_point(top: Option<Site<'p>>) -> Self {
        Sites {
            at: top,
            ..Sites::default()
        }
    }

    /// These sites with instance `inst`'s body left at point `at` (`Crossing::Resumed`).
    pub(super) fn with_body(self, inst: Id, at: Option<Site<'p>>) -> Self {
        Sites {
            bodies: vec![(inst, at)],
            ..self
        }
    }

    /// Where control is.
    pub(super) fn point(&self) -> Option<Site<'p>> {
        self.at
    }

    /// The expression control is at, if the point is one.
    pub(super) fn expr(&self) -> Option<&'p Expr> {
        self.at.and_then(Site::expr)
    }

    /// The point the last body of instance `inst` crossed was left at.
    fn body_point(&self, inst: Id) -> Option<Option<Site<'p>>> {
        self.bodies
            .iter()
            .rfind(|&&(i, _)| i == inst)
            .map(|&(_, at)| at)
    }

    /// Leaving instance `inst`'s `with` on the way to a scheduling point: control takes up the
    /// point of the body of it crossed, if any (`M::point_where`).
    fn take_up_body(&mut self, inst: Id) {
        if let Some(at) = self.body_point(inst) {
            self.at = at;
        }
    }

    pub(super) fn cross(&mut self, c: Crossing<'p>) {
        let resumed = std::mem::take(&mut self.resumed);
        match c {
            Crossing::Inside => self.resumed = resumed,
            Crossing::To(at) => self.at = at,
            Crossing::ResumeRet(at) => {
                self.at = at;
                self.resumed = true;
            }
            Crossing::Clause { inst, at } => {
                if resumed {
                    self.escaped.push(inst);
                }
                self.at = at;
            }
            // Every suspended clause of the instance under its body (a `resume` whose body a
            // later suspension re-captured leaves one per suspension) takes up the body's point:
            // the body is still running there.
            Crossing::Resumed(inst, with) => self.at = self.body_point(inst).unwrap_or(with),
            Crossing::Body(inst) => self.bodies.push((inst, self.at)),
            // What a body an inline clause resumed aborts with leaves the `with` at the `with`:
            // the check charges a resumed body's edges there.
            Crossing::Outer(inst, with) => {
                if self.escaped.contains(&inst) {
                    self.at = with;
                }
            }
        }
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// Records a walked step: an edge with the spans of its point and node, or a node whose site
    /// this run could not name.
    pub(super) fn walked(&mut self, step: Result<(Edge, Span, Span), Node>) {
        let span = self.span;
        if let Some(w) = self.walk.as_deref_mut() {
            match step {
                Ok((e, at, node)) => w.record(e, at, node, &self.made),
                Err(n) => w.unsited(n, span, &self.made),
            }
        }
    }

    /// What passing frame `f` on the way down the stack does to where control is (`Sites`).
    pub(super) fn crossing(&self, f: &K<'p>) -> Crossing<'p> {
        let with = |inst: Id| self.insts.peek(inst).with.map(Site::At);
        match *f {
            K::Call { inline: true, .. } => Crossing::Inside,
            K::Call { site, .. } => Crossing::To(site.map(Site::At)),
            K::ResumeRet { site, .. } => Crossing::ResumeRet(site.map(Site::At)),
            K::Clause {
                inst,
                site,
                captured: None,
                ..
            } => Crossing::Clause {
                inst,
                at: site.map(Site::At),
            },
            K::Clause {
                inst,
                captured: Some(_),
                ..
            }
            | K::Finally { inst, .. } => Crossing::Resumed(inst, with(inst)),
            // A task's delimiter leaves no body point: the task runs as the `with` body's code at
            // the `with` (R-Held clause 8), so a `finally` or clause under it is at the `with`.
            K::WithBody {
                inst, task: false, ..
            } => Crossing::Body(inst),
            K::WithOuter { inst, .. } => Crossing::Outer(inst, with(inst)),
            K::DropBody { site, .. } => Crossing::To(site.map(Site::At)),
            _ => Crossing::Inside,
        }
    }

    /// Where control is in the activation of block activation `scope`, `None` when it is on no
    /// stack and `Some(None)` when it is but the run cannot name the point: on the running
    /// stack, the running point carried down to that block's frame (`crossing`); in a suspended
    /// continuation, the point it was suspended at, carried down alike. While `dropped`
    /// releases an owner, the running code is at the release's point.
    fn point_found(&self, scope: Id) -> Option<Option<Site<'p>>> {
        let conts = (self.conts.untracked()).filter_map(|c| match &c.state {
            ContState::Fresh(frames) => Some((&frames[..], c.site.map(Site::At))),
            ContState::Resumed | ContState::Cancelled => None,
        });
        let top = self.releasing.unwrap_or(self.point.map(Site::At));
        std::iter::once((&self.k[..], top))
            .chain(conts)
            .find_map(|(frames, top)| self.point_among(frames, top, scope))
    }

    /// Region owner `r`'s backing is about to run a clause: for the code of the activation
    /// that made `r`, where control is in it, while it is on a stack. There the backing is in
    /// view, so a check that does not enter it there lost it on its way through a release, a
    /// callee, a clause, a `finally` or a closure.
    pub(super) fn backing_ran(&mut self, r: Id) {
        if self.walk.is_none() {
            return;
        }
        let Some(at) = (self.regions[r].made_in).and_then(|s| self.point_found(s)) else {
            return;
        };
        walk!(
            self,
            match at {
                Some(at) => {
                    let (point, span) = at.point();
                    Ok((Edge::Backing { at: point }, span, span))
                }
                None => Err(Node::Backing),
            }
        );
    }

    /// `point_in` over `frames`, where control is at `top` above them: `None` when `scope` is
    /// not among them (`point_where`).
    fn point_among(
        &self,
        frames: &[K<'p>],
        top: Option<Site<'p>>,
        scope: Id,
    ) -> Option<Option<Site<'p>>> {
        self.point_where(
            frames,
            top,
            |f| matches!(*f, K::Stmts { scope: s, .. } | K::Tail { scope: s, .. } if s == scope),
        )
    }

    /// Where control is above the topmost of `frames` that `stop` picks, carried down from
    /// `top`: `None` when there is none. A clause's suspension is a scheduling point where it
    /// is performed, so leaving a `with` keeps the point (`Crossing::Outer` concerns aborts),
    /// but one whose body the walk passed is at that body's point: a prelude executor resumes
    /// or cancels a body with no clause frame of its own between (`K::ResumeRet` straight on
    /// the `with`).
    fn point_where(
        &self,
        frames: &[K<'p>],
        top: Option<Site<'p>>,
        stop: impl Fn(&K<'p>) -> bool,
    ) -> Option<Option<Site<'p>>> {
        let mut sites = Sites::from_point(top);
        for f in frames.iter().rev() {
            if stop(f) {
                return Some(sites.point());
            }
            match self.crossing(f) {
                Crossing::Outer(inst, _) => sites.take_up_body(inst),
                c => sites.cross(c),
            }
        }
        None
    }

    /// The outermost block activation of the running activation: the frames down to its
    /// bottom frame (`crossing`), through the `with`s it runs and the closures it runs inline.
    /// A closure's activation, entered as a callee, is the code of the one that made it
    /// (`Closure::made_in`), as the check checks a literal's body where it is written. A resumed
    /// body's stops at its `resume`, which a closure made there rarely outlives.
    pub(super) fn activation_scope(&self) -> Option<Id> {
        let mut scope = None;
        for f in self.k.iter().rev() {
            match *f {
                K::Stmts { scope: s, .. } | K::Tail { scope: s, .. } => scope = Some(s),
                K::Call {
                    inline: false,
                    made_in: Some(m),
                    ..
                } => return Some(m),
                _ => match self.crossing(f) {
                    Crossing::Inside | Crossing::Body(_) | Crossing::Outer(..) => {}
                    _ => break,
                },
            }
        }
        scope
    }

    /// Whether closure `cl`, called by name at `e`, runs as the code of the activation that
    /// made it: control there, or in the body of another closure it made that runs as a
    /// callee (a spawned child's), is at this call, so its body's points are that code's,
    /// where the check runs it (`run_closure_here`, the capture keeping the literal's
    /// signature). One handed to another activation of its unit (a recursive call's argument)
    /// is a callback there, entered from the call.
    pub(super) fn runs_inline(&self, cl: &Closure<'p>, e: &'p Expr) -> bool {
        let Some(m) = cl.made_in else { return false };
        let made = |f: &K<'p>| match *f {
            K::Stmts { scope, .. } | K::Tail { scope, .. } => scope == m,
            K::Call {
                inline: false,
                made_in,
                ..
            } => made_in == Some(m),
            _ => false,
        };
        matches!(self.point_where(&self.k, Some(Site::At(e)), made),
            Some(Some(Site::At(at))) if std::ptr::eq(at, e))
    }
}
