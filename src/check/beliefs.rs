//! What a probe records during the normal check: the belief hooks the walk and the unit set-up
//! call (`probe_expr`, `probe_edge`, `probe_summary`, …), the line probe's rendering of flow state,
//! summaries and diagnostics, and the run-order edges a check visits (`visit`). `explain` and
//! `run_graph` read what they recorded.

use std::panic::Location;
use std::sync::Arc;

use super::probe::{Event, Point};
use super::*;

impl LineProbe<'_> {
    pub(super) fn loc(&self, s: Span) -> String {
        match s.file {
            FileId::Prelude => format!("<prelude>:{}", self.sm.loc(s)),
            _ if s == Span::default() => "-".into(),
            _ => self.sm.loc(s).to_string(),
        }
    }
    /// Whether `s` starts on the explained line.
    fn on_line(&self, s: Span) -> bool {
        let at = self.sm.offset(s);
        (self.line.iter()).any(|l| s.file == l.file && l.lo <= at && at <= l.hi)
    }
}

fn join<I: IntoIterator<Item = String>>(items: I) -> String {
    items.into_iter().collect::<Vec<_>>().join(", ")
}

fn set<I: IntoIterator<Item = String>>(items: I) -> String {
    format!("{{{}}}", join(items))
}

fn caps_list(caps: &[CapArg]) -> String {
    if caps.is_empty() {
        return String::new();
    }
    format!("[{}]", join(caps.iter().map(|c| c.to_string())))
}

/// A one-line rendering of `e`: nested blocks and initialisers elided.
fn head(e: &Expr) -> String {
    let list = |args: &[Expr]| join(args.iter().map(head));
    match &e.kind {
        ExprKind::Unit => "()".into(),
        ExprKind::Int(n) => n.to_string(),
        ExprKind::IntLit(n, Some(t)) => format!("{n}{t}"),
        ExprKind::IntLit(n, None) => n.to_string(),
        ExprKind::FloatLit(s, t) => format!("{s}{}", t.map_or("", |t| t.name())),
        ExprKind::Bool(b) => b.to_string(),
        ExprKind::Char(c) => format!("'{}'", crate::syntax::encode_char(*c)),
        ExprKind::Str(s) => format!("{s:?}"),
        ExprKind::ByteStr(b) => format!("b\"{}\"", crate::syntax::encode_bytes(b)),
        ExprKind::Var(x) | ExprKind::Const(x, _) => x.clone(),
        ExprKind::StructLit(n, _, _) => format!("{n} {{ .. }}"),
        ExprKind::ArrayLit(es) => format!("[{}]", list(es)),
        ExprKind::New {
            cap,
            init: NewInit::Value(x),
            ..
        } => format!("new[{cap}] ({})", head(x)),
        ExprKind::New { cap, name, .. } => format!("new[{cap}] {name} {{ .. }}"),
        ExprKind::Field(b, f) => format!("{}.{f}", head(b)),
        ExprKind::Borrow(m, p) => format!("{}{}", m.prefix(), head(p)),
        ExprKind::Deref(b, _) => format!("*{}", head(b)),
        ExprKind::Assign(p, r) => format!("{} = {}", head(p), head(r)),
        ExprKind::Call {
            callee, caps, args, ..
        } => {
            format!("{callee}{}({})", caps_list(caps), list(args))
        }
        ExprKind::Perform { cap, op, args } => format!("{cap}.{op}({})", list(args)),
        ExprKind::If(c, ..) => format!("if {} {{ .. }} else {{ .. }}", head(c)),
        ExprKind::With {
            cap,
            handler,
            caps,
            args,
            ..
        } => format!(
            "with {cap} = {handler}{}({}) {{ .. }}",
            caps_list(caps),
            list(args)
        ),
        ExprKind::Activate { region, .. } => format!("with {region} {{ .. }}"),
        ExprKind::Discard(x) => format!("discard {x}"),
        ExprKind::Forget(x) => format!("forget {x}"),
        ExprKind::Destroy { caps, var } => {
            format!("destroy{} {var}", caps_list(caps.as_deref().unwrap_or(&[])))
        }
        ExprKind::Event(x) => format!("event({})", head(x)),
        ExprKind::Loop(None, _) => "loop { .. }".into(),
        ExprKind::Loop(Some(l), _) => format!("loop '{l} {{ .. }}"),
        ExprKind::For { var, inclusive, .. } => {
            let r = if *inclusive { "..=" } else { ".." };
            format!("for {var} in _{r}_ {{ .. }}")
        }
        ExprKind::Block(_) => "{ .. }".into(),
        ExprKind::Shield(_) => "shield { .. }".into(),
        ExprKind::Unsafe(_) => "unsafe { .. }".into(),
        ExprKind::Within(b, _) => format!("within {b} {{ .. }}"),
        ExprKind::Par { cap, var, n, .. } => {
            format!("par[{cap}] {var} in 0..{} {{ .. }}", head(n))
        }
        ExprKind::OnAbort(b, _) => format!("{} on_abort ..", head(b)),
        ExprKind::Dyn { cap, closure, .. } => format!("dyn[{cap}] {}", head(closure)),
        ExprKind::Closure { params, .. } => {
            format!(
                "fn({}) {{ .. }}",
                join(params.iter().map(|p| p.name.clone()))
            )
        }
        ExprKind::Binary(op, a, b) => {
            let op = match op {
                BinOp::Lt => "<",
                BinOp::Gt => ">",
                BinOp::Le => "<=",
                BinOp::Ge => ">=",
                BinOp::Eq => "==",
                BinOp::WrapAdd => "+%",
                BinOp::WrapSub => "-%",
                BinOp::WrapMul => "*%",
            };
            format!("{} {op} {}", head(a), head(b))
        }
        ExprKind::Resume(k, v) => format!("resume({k}, {})", head(v)),
        ExprKind::Cancel(k) => format!("cancel({k})"),
        ExprKind::Abort(v) => format!("abort({})", head(v)),
        ExprKind::Match {
            mode, scrutinee, ..
        } => format!("match {}{} {{ .. }}", mode.prefix(), head(scrutinee)),
        ExprKind::Return(None) => "return".into(),
        ExprKind::Return(Some(v)) => format!("return {}", head(v)),
        ExprKind::Break(None, None) => "break".into(),
        ExprKind::Break(Some(l), None) => format!("break '{l}"),
        ExprKind::Break(None, Some(v)) => format!("break {}", head(v)),
        ExprKind::Break(Some(l), Some(v)) => format!("break '{l} {}", head(v)),
        ExprKind::Continue(None) => "continue".into(),
        ExprKind::Continue(Some(l)) => format!("continue '{l}"),
        ExprKind::Hole(h, None) => format!("?{h}"),
        ExprKind::Hole(h, Some((t, _))) => format!("?{h}: {t}"),
        ExprKind::Uninit => "uninit".to_string(),
        ExprKind::WithCanon {
            cap, effect, caps, ..
        } => format!("with {cap} = canon {effect}{} {{ .. }}", caps_list(caps)),
        ExprKind::FieldLoop { var, domain, .. } => match domain {
            LoopDomain::Variants(t, _) => format!("comptime for {var} in variants<{t}>() {{ .. }}"),
            LoopDomain::Fields(t, _) => format!("comptime for {var} in fields<{t}>() {{ .. }}"),
            LoopDomain::VariantFields(v, _) => {
                format!("comptime for {var} in {v}.fields() {{ .. }}")
            }
        },
        ExprKind::ReflectField(b, f) => format!("{}.[{f}]", head(b)),
        ExprKind::Reflect(ReflectQuery::Name(b)) => format!("{b}.name"),
        ExprKind::Reflect(ReflectQuery::Index(b)) => format!("{b}.index"),
        ExprKind::Reflect(ReflectQuery::TypeName(t, _)) => format!("type_name<{t}>()"),
        ExprKind::VariantMatch {
            mutability,
            scrutinee,
            variant,
            ..
        } => format!(
            "match {}{} {{ [{variant}] .. }}",
            mutability.prefix(),
            head(scrutinee)
        ),
        ExprKind::ReflectLit { domain, clause } => {
            let fields = match clause {
                Some(c) => format!(" [{}]: .. ", c.field),
                None => String::new(),
            };
            match domain {
                LoopDomain::Variants(t, _) | LoopDomain::Fields(t, _) => {
                    format!("{t} {{{fields}}}")
                }
                LoopDomain::VariantFields(v, _) => format!("[{v}] {{{fields}}}"),
            }
        }
        ExprKind::ReflectMatch {
            mutability,
            scrutinee,
            variant,
            ..
        } => format!(
            "comptime match {}{} {{ [{variant}] .. }}",
            mutability.prefix(),
            head(scrutinee)
        ),
    }
}

pub(super) fn render_summary(f: Callee, s: &InstSummary) -> String {
    let cap = |i: &usize| (f.caps.get(*i)).map_or_else(|| format!("#{i}"), |c| c.name.clone());
    let param = |i: &usize| (f.params.get(*i)).map_or_else(|| format!("#{i}"), |p| p.name.clone());
    let callbacks = (f.params.iter().zip(&s.callbacks)).filter_map(|(p, cb)| {
        let cb = cb.as_ref()?;
        Some(format!(
            "{}: env {} reenters {} pinned {} holds {}",
            p.name,
            cb.env,
            set(cb.reenters.iter().map(cap)),
            !cb.pinned.is_empty(),
            set(cb.holds.iter().map(param))
        ))
    });
    let l = &s.loans;
    let x = |e: &bool| if *e { "!" } else { "" };
    let loans = (l.caps.iter())
        .map(|(a, b, e)| format!("{}{}->{}", cap(a), x(e), cap(b)))
        .chain((l.over.iter()).map(|(a, b, e)| format!("{}{}->over {}", cap(a), x(e), cap(b))))
        .chain((l.calls.iter()).map(|(a, g, e)| format!("{}{}->{g}()", cap(a), x(e))));
    // Printed only where there is one, as few summaries have it (decision 1500).
    let tokens = match s.holds_tokens.is_empty() {
        true => String::new(),
        false => format!(" holds_tokens {}", set(s.holds_tokens.keys().map(cap))),
    };
    let frames = match s.holds_frames.is_empty() {
        true => String::new(),
        false => format!(" holds_frames {}", set(s.holds_frames.keys().map(cap))),
    };
    let aborts = match s.holds_aborts.is_empty() {
        true => String::new(),
        false => format!(" holds_aborts {}", set(s.holds_aborts.keys().map(cap))),
    };
    format!(
        "callbacks {} migrates {} aborts {} holds_params {} borrows_caps {} holds_caps {} cap_reenters {} cleanup_on {} sched {} loans {}{tokens}{frames}{aborts}",
        set(callbacks),
        sigtext::fact(&s.migrates, f.caps),
        set(sigtext::aborts(s, f.caps)),
        set(s.holds_params.keys().map(param)),
        set(s.borrows_caps.iter().map(cap)),
        set(s.holds_caps.iter().map(cap)),
        set((s.cap_reenters.iter()).map(|(x, u)| format!("{}->{}", cap(x), cap(u)))),
        set(s.cleanup_on.iter().map(cap)),
        sigtext::fact(&s.sched, f.caps),
        set(loans),
    )
}

/// How a dependency node or local is named: its diagnostic label, tagged by kind where the
/// label alone is ambiguous, and with its id when another node shares that name.
fn node_name(ctx: &Ctx, id: usize) -> String {
    let l = &ctx.locals[id];
    let base = match l.kind {
        LocalKind::Instance => format!("{}[inst]", l.name),
        LocalKind::Generation => format!("{}[gen]", l.name),
        LocalKind::Child => format!("<{}>[child]", l.name),
        _ => l.label(),
    };
    let shared = (ctx.locals.iter().enumerate())
        .any(|(j, o)| j != id && o.kind == l.kind && o.name == l.name);
    if shared { format!("{base}#{id}") } else { base }
}

/// The capabilities bound at `level`, which an edge to it reaches.
fn level_name(ctx: &Ctx, level: Level) -> String {
    let names: Vec<&str> = (ctx.scopes.iter().flatten())
        .filter_map(|(n, b)| match b {
            Binding::Cap(c) if c.level == level => Some(n.as_str()),
            _ => None,
        })
        .collect();
    match names.as_slice() {
        [] => format!("level {level}"),
        _ => format!("{}@{level}", names.join("/")),
    }
}

/// The names of nodes `ids`, as a set.
fn names<'a>(ctx: &Ctx, ids: impl IntoIterator<Item = &'a usize>) -> String {
    set(ids.into_iter().map(|&id| node_name(ctx, id)))
}

fn pending(ctx: &Ctx) -> Option<String> {
    (!ctx.pending.is_empty()).then(|| format!("pending: {}", names(ctx, &ctx.pending)))
}

impl<'p> Checker<'p> {
    /// Whether a belief at `span` is recorded: on the explained line, not a ghost check, and
    /// beliefs asked for.
    fn probing(&self, span: Span) -> bool {
        self.typing(span)
            && self
                .line_probe()
                .is_some_and(|p| p.records == Records::Beliefs)
    }

    /// Whether the type of an expression at `span` is recorded: on the explained line, and not
    /// a ghost check.
    fn typing(&self, span: Span) -> bool {
        self.mute == 0 && self.line_probe().is_some_and(|p| p.on_line(span))
    }

    fn line_probe(&self) -> Option<&LineProbe<'p>> {
        match self.probe.as_deref() {
            Some(Probe::Line(p)) => Some(p),
            Some(Probe::Sites(_)) | None => None,
        }
    }

    fn line_probe_mut(&mut self) -> Option<&mut LineProbe<'p>> {
        match self.probe.as_deref_mut() {
            Some(Probe::Line(p)) => Some(p),
            Some(Probe::Sites(_)) | None => None,
        }
    }

    /// `s` as explanations print it; only a probing checker renders locations.
    fn loc(&self, s: Span) -> String {
        self.line_probe().map_or_else(String::new, |p| p.loc(s))
    }

    fn record(
        &mut self,
        at: Span,
        lines: Vec<String>,
        used: Option<(usize, String, Arc<InstSummary>)>,
    ) {
        let at = self.loc(at);
        if let Some(p) = self.line_probe_mut() {
            p.events.push(Event {
                at,
                lines,
                used,
                expr: None,
            });
        }
    }

    fn origins_text(&self, ctx: &Ctx, flow: &Flow, origins: &BTreeSet<usize>) -> String {
        set(origins.iter().map(|&o| {
            let dead = if self.dead(ctx, flow, o) {
                "(dead)"
            } else {
                ""
            };
            format!("{}{dead}", node_name(ctx, o))
        }))
    }

    fn eff_text(&self, ctx: &Ctx, e: &Eff) -> String {
        let targets = |levels: &VecSet<Level>| {
            set(levels.iter().map(|&l| match e.level_site(l) {
                Some(s) => format!("{} from {}", level_name(ctx, l), self.loc(s)),
                None => level_name(ctx, l),
            }))
        };
        let mut parts = Vec::new();
        if !e.aborts.is_empty() {
            parts.push(format!("A->{}", targets(&e.aborts)));
        }
        if !e.susp.is_empty() {
            parts.push(format!("S->{}", targets(&e.susp)));
        }
        if e.migrates() {
            parts.push("strict".into());
        }
        let row = e.names();
        if !row.is_empty() {
            parts.push(format!("row {}", set(row.iter().map(Atom::to_string))));
        }
        if !e.calls.is_empty() {
            parts.push(format!("calls {}", set(e.calls.iter().cloned())));
        }
        if parts.is_empty() {
            "no edges".into()
        } else {
            parts.join(" ")
        }
    }

    fn closure_text(&self, ctx: &Ctx, c: &ClosureSig) -> String {
        let captured = c.captured.iter().map(|(n, t)| format!("{n}: {t}"));
        let caps = c.cap_sigs.iter().map(|(n, s, _)| format!("{n}: {s}"));
        format!(
            "closure: eff {} captures {} caps {} writes {} opaque {}",
            self.eff_text(ctx, &c.eff),
            set(captured),
            set(caps),
            set((c.writes.iter().map(|&w| ctx.write_name(w).to_string())).collect::<BTreeSet<_>>()),
            set(c.opaque.iter().cloned()),
        )
    }

    fn local_line(&self, ctx: &Ctx, flow: &Flow, id: usize) -> String {
        let l = &ctx.locals[id];
        let owned = flow.get(id);
        let state = match (l.kind.is_node(), owned) {
            (true, true) => "alive",
            (true, false) => "dead",
            (false, true) => "owned",
            (false, false) if flow.maybe.contains(&id) => "maybe-owned",
            (false, false) => "moved",
        };
        let mut s = format!(
            "{}: {} {state} level {} origins {}",
            node_name(ctx, id),
            l.ty(),
            l.level,
            self.origins_text(ctx, flow, flow.origins(id))
        );
        let reach = flow.reach(flow.origins(id));
        if reach != *flow.origins(id) {
            s += &format!(" reaches {}", self.origins_text(ctx, flow, &reach));
        }
        if owned && self.owes(l) {
            s += if self.local_is_linear(l) {
                " must-consume"
            } else {
                " must-destroy"
            };
        }
        if self.owns_cont(l.ty()) {
            s += &format!(" owner {:?}", flow.owner(id)).to_lowercase();
        }
        if ctx.guarded(id) {
            s += " guarded";
        }
        if l.captured {
            s += " captured";
        }
        if l.elsewhere {
            s += " elsewhere";
        }
        if let Some(r) = &l.region {
            s += &format!(" region {r}");
        }
        s
    }

    /// The flow state at a point: path markers, live set, pending operands, guards,
    /// capabilities and every local in scope.
    fn state_lines(&self, ctx: &Ctx, flow: &Flow, live: &[usize]) -> Vec<String> {
        let mut out = Vec::new();
        let aborted = set(flow.aborted.keys().map(|&l| level_name(ctx, l)));
        out.push(format!(
            "path: {} aborts-recorded-to {aborted}",
            if flow.dead { "dead" } else { "reachable" }
        ));
        out.push(format!("live: {}", names(ctx, live)));
        out.extend(pending(ctx));
        for g in &ctx.guards {
            out.push(format!(
                "guard level {} consumes {} names {}",
                g.site.level,
                names(ctx, &g.consumed),
                names(ctx, &g.touched)
            ));
        }
        for (n, b) in ctx.scopes.iter().flatten() {
            if let Binding::Cap(c) = b {
                let mut s = format!("cap {n}@{}: {}", c.level, c.sig);
                if let Some(node) = c.node {
                    s += &format!(" node {}", self.origins_text(ctx, flow, &[node].into()));
                }
                out.push(s);
            }
        }
        let facts = flow
            .facts
            .describe(&|t| ctx.term_name(t, &|id| node_name(ctx, id)));
        if !facts.is_empty() {
            out.push(format!("facts: {}", facts.join(", ")));
        }
        out.extend(ctx.in_scope().map(|id| self.local_line(ctx, flow, id)));
        out
    }

    /// Statement `p` is about to be checked: records its entry state when it is on the line.
    pub(super) fn probe_enter(&mut self, ctx: &mut Ctx, flow: &Flow, p: Point<'_>) {
        let (span, e) = match p {
            Point::Stmt(Stmt::Let { init, span, .. }) => (*span, init),
            Point::Stmt(Stmt::Expr(e)) | Point::Tail(e) => (e.span, e),
        };
        if let Some(pr) = self.line_probe_mut() {
            pr.stmts.push(span);
        }
        if !self.probing(span) {
            return;
        }
        let what = match p {
            Point::Stmt(Stmt::Let { name, ty, init, .. }) => match ty {
                Some(t) => format!("stmt let {name}: {t} = {}", head(init)),
                None => format!("stmt let {name} = {}", head(init)),
            },
            Point::Stmt(Stmt::Expr(e)) => format!("stmt {}", head(e)),
            Point::Tail(e) => format!("tail {}", head(e)),
        };
        // What the enclosing block evaluates after the statement: live across its edges.
        Liveness::push(&mut ctx.live, self.live.after_expr(e));
        let live = self.live(ctx, flow);
        ctx.live.pop();
        let mut lines = vec![what];
        lines.extend(self.state_lines(ctx, flow, &live));
        self.record(span, lines, None);
    }

    pub(super) fn probe_leave(&mut self) {
        if let Some(p) = self.line_probe_mut() {
            p.stmts.pop();
        }
    }

    /// `e` has been checked to `info`: records its facts when it is on the line.
    pub(super) fn probe_expr(&mut self, ctx: &Ctx, flow: &Flow, e: &Expr, info: &ExprInfo) {
        if !self.typing(e.span) {
            return;
        }
        if e.is_literal() || !self.probing(e.span) {
            if let Some(p) = self.line_probe_mut() {
                p.events.push(Event {
                    at: String::new(),
                    lines: Vec::new(),
                    used: None,
                    expr: Some(TypedExpr::of(e, &info.ty)),
                });
            }
            return;
        }
        let mut lines = vec![format!(
            "expr {}: {}  eff {}  origins {}",
            head(e),
            info.ty,
            self.eff_text(ctx, &info.eff),
            self.origins_text(ctx, flow, &info.origins)
        )];
        match &e.kind {
            ExprKind::Perform { cap, op, .. } => {
                if let Some(Binding::Cap(c)) = ctx.lookup(cap) {
                    let kind = c.sig.kinds.get(op).map_or("?".into(), |k| k.to_string());
                    lines.push(format!(
                        "op {cap}.{op}: {kind} (declared by the {} capability bound at level {})",
                        c.sig.key(),
                        c.level
                    ));
                }
            }
            ExprKind::Call { callee, .. } => {
                if let Some(Binding::Local(id)) = ctx.lookup(callee) {
                    if let Some(c) = &ctx.locals[*id].closure {
                        lines.push(format!("callee {}", self.closure_text(ctx, c)));
                    } else if let Some(env) = ctx.callbacks.get(callee) {
                        lines.push(format!("callee callback parameter, envelope so far {env}"));
                    }
                }
            }
            _ => {}
        }
        if let Some(c) = &info.closure {
            lines.push(format!("value {}", self.closure_text(ctx, c)));
        }
        self.record(e.span, lines, None);
        if let Some(ev) = self.line_probe_mut().and_then(|p| p.events.last_mut()) {
            ev.expr = Some(TypedExpr::of(e, &info.ty));
        }
    }

    /// An R-Edge program point: the edges it takes and what is live across them.
    pub(super) fn probe_edge(
        &mut self,
        ctx: &Ctx,
        flow: &Flow,
        here: &Eff,
        span: Span,
        what: &str,
    ) {
        let takes = here.edges() != Edges::default() || here.migrates();
        if !takes || !self.probing(span) {
            return;
        }
        let live = self.live(ctx, flow);
        let mut lines = vec![
            format!("edge point {what}: {}", self.eff_text(ctx, here)),
            format!("live: {}", names(ctx, &live)),
        ];
        for &t in &here.aborts {
            let owed = ctx.in_scope().filter_map(|id| {
                let l = &ctx.locals[id];
                (l.level > t && flow.get(id) && self.owes(l)).then(|| {
                    let g = if ctx.guarded(id) {
                        "guarded"
                    } else {
                        "unguarded"
                    };
                    format!("{} {g}", node_name(ctx, id))
                })
            });
            lines.push(format!(
                "A->{} crosses owed values {}",
                level_name(ctx, t),
                set(owed)
            ));
        }
        lines.extend(pending(ctx));
        if flow.dead {
            lines.push("path: dead".into());
        }
        self.record(span, lines, None);
    }

    /// A call at `site` used summary `s` of `f`'s body instance `id`.
    pub(super) fn probe_summary(&mut self, f: Callee, id: usize, s: &Arc<InstSummary>, site: Span) {
        if !self.probing(site) {
            return;
        }
        let checked = self.checked(id);
        let lines = vec![format!(
            "call `{}` -> body instance #{id}; summary used ({checked}): {}",
            f.name,
            render_summary(f, s)
        )];
        self.record(site, lines, Some((id, f.name.to_string(), Arc::clone(s))));
    }

    /// A call at `site` of declared function `f`: its callers read its committed entry `s`.
    pub(super) fn probe_declared(&mut self, f: Callee, s: &Arc<InstSummary>, site: Span) {
        if !self.probing(site) {
            return;
        }
        let lines = vec![format!(
            "call `{}` -> its committed interface; summary used (declared): {}",
            f.name,
            render_summary(f, s)
        )];
        self.record(site, lines, None);
    }

    /// A `destroy` at `site` runs the drop glue of `s`, body instance `id`.
    pub(super) fn probe_drop(&mut self, s: &StructDecl, id: usize, site: Span) {
        if !self.probing(site) {
            return;
        }
        let lines = vec![format!("drop glue of `{}` -> body instance #{id}", s.name)];
        self.record(site, lines, None);
    }

    fn checked(&self, id: usize) -> &'static str {
        if self.view.summary(id).is_some() {
            "checked"
        } else {
            "optimistic: not checked yet"
        }
    }

    /// A `with` at `site` checked its supply against `h`'s body instance `id`, whose
    /// interface is `s`.
    pub(super) fn probe_handler(
        &mut self,
        h: &HandlerDecl,
        id: usize,
        s: &InstSummary,
        site: Span,
    ) {
        if !self.probing(site) {
            return;
        }
        let checked = self.checked(id);
        let bounds =
            (h.caps.iter().zip(&s.bounds)).map(|(p, b)| format!("{}: {}", p.name, b.assumed()));
        let iface = (s.handler.as_ref()).map_or_else(String::new, |i| format!("; {i}"));
        let lines = vec![format!(
            "with `{}` -> body instance #{id} ({checked}): bounds {}{iface}",
            h.name,
            set(bounds)
        )];
        self.record(site, lines, None);
    }

    /// The diagnostic just pushed, emitted by the checker at `from` while checking the
    /// innermost statement in progress, if any.
    pub(super) fn probe_diag(&mut self, from: &'static Location<'static>) {
        let Some(d) = self.diags.last() else { return };
        let event = self.emitted(d, from, |p| match p.stmts.last() {
            Some(&s) => format!("while checking the statement at {}", p.loc(s)),
            None => "while checking no statement (a declaration, or a scope or body end)".into(),
        });
        if let Some((at, lines)) = event {
            self.record(at, lines, None);
        }
    }

    /// Records `d`, a diagnostic no check emitted (the rounds' `Driver::no_fixpoint`), as
    /// emitted by the caller, as `err_blamed` records a check's.
    #[track_caller]
    pub(super) fn probe_unchecked(&mut self, d: &Diag) {
        let event = self.emitted(d, Location::caller(), |_| {
            "when a round repeated an earlier round's summaries (`Driver::no_fixpoint`)".into()
        });
        if let Some((at, lines)) = event {
            self.record(at, lines, None);
        }
    }

    /// The event of diagnostic `d`, emitted at `from` while doing what `during` renders, if
    /// the line probe records it.
    fn emitted(
        &self,
        d: &Diag,
        from: &'static Location<'static>,
        during: impl FnOnce(&LineProbe<'_>) -> String,
    ) -> Option<(Span, Vec<String>)> {
        if !self.probing(d.span) {
            return None;
        }
        let p = self.line_probe()?;
        let lines = vec![
            format!("error[{}]: {}", d.rule, d.message(p.sm)),
            format!("emitted by {}:{} {}", from.file(), from.line(), during(p)),
        ];
        Some((d.span, lines))
    }
}
