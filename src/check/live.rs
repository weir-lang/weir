//! Liveness facts, computed once per program: which names a code unit may still evaluate after
//! each point (R-Edge's `L(p)`).
//!
//! Every node of a code unit gets a position in evaluation order, so the code an enclosing
//! expression or block runs after a child is a range of positions. A `loop` body's range is the
//! whole body (its back edge), and an `if` branch has nothing after it inside the `if`. While a
//! node is checked, `Ctx::live` holds the ranges of its ancestors; a name is live when one of its
//! uses lies in one of them.

use super::*;

#[derive(Debug, PartialEq)]
pub(super) struct Liveness {
    /// Per item (`ItemId`): where its expressions' and blocks' entries start in the tables below.
    expr_base: Vec<u32>,
    block_base: Vec<u32>,
    /// Per expression: the position of its own evaluation, after its operands.
    end: Vec<u32>,
    /// Per expression: the exclusive end of what its parent evaluates after it.
    stop: Vec<u32>,
    /// Per block: the positions live while it runs, relative to its parent.
    block: Vec<(u32, u32)>,
    /// Per `Uses` slot: the positions where its name is used, ascending.
    uses: Vec<Vec<u32>>,
    /// The slot of each local name.
    locals: FxMap<String, Uses>,
    /// The slot of each field of `self`, by its position in the handler's state or the dropped
    /// struct; positions are program-wide, so units share a slot per field position.
    self_fields: Vec<Uses>,
    /// The names each item stores into through a place it roots at without a `*`: `x = …`,
    /// `x.f = …`, `&mut x…`, or a `match` on `&mut x…` (W-ClosureBorrow clause 6). Keyed by
    /// item, so a unit's verdict reads its own code only (decision 338).
    stored: HashMap<ItemId, HashSet<String>>,
    /// The items that write through a reference (`*x = …`, `&mut *x`, a `match` on one), or hand
    /// a reference to a call, a handler or a `with`, which may write through it.
    through: HashSet<ItemId>,
}

/// The uses of one name liveness tracks: a local, or a field of `self` (`Liveness::local`,
/// `Liveness::self_field`). Resolved once where the local is declared.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Uses(u32);

/// The position of field `name` in `fields`: what `self.name` is tracked by (the first field
/// of that name, as W-Name reports a second).
pub(super) fn field_position(fields: &[Param], name: &str) -> Option<usize> {
    fields.iter().position(|p| p.name == name)
}

/// One enclosing range of live positions; `next` links to the next enclosing range not merged
/// into this one.
#[derive(Clone, Copy)]
pub(super) struct LiveRange {
    lo: u32,
    hi: u32,
    next: Option<usize>,
}

impl Liveness {
    pub(super) fn new(prog: &Program) -> Self {
        let (mut exprs, mut blocks) = (0, 0);
        let (mut expr_base, mut block_base) = (Vec::new(), Vec::new());
        for n in &prog.items {
            expr_base.push(exprs);
            block_base.push(blocks);
            exprs += n.exprs;
            blocks += n.blocks;
        }
        let mut w = Walk {
            live: Liveness {
                expr_base,
                block_base,
                end: vec![0; exprs as usize],
                stop: vec![0; exprs as usize],
                block: vec![(0, 0); blocks as usize],
                uses: Vec::new(),
                locals: FxMap::default(),
                self_fields: Vec::new(),
                stored: HashMap::new(),
                through: HashSet::new(),
            },
            next: 0,
            fields: &[],
            kids: Vec::new(),
            blocks: Vec::new(),
        };
        for f in &prog.fns {
            w.block(&f.body);
        }
        for b in prog.externs.iter().filter_map(|x| x.body.as_ref()) {
            w.block(b);
        }
        for h in prog.handlers.iter().chain(&prog.canon_bounds) {
            w.fields = &h.fields;
            for c in &h.clauses {
                w.block(&c.body);
            }
            if let Some(f) = &h.finally {
                w.block(f);
            }
        }
        for s in &prog.structs {
            if let Some(d) = &s.drop {
                w.fields = &s.fields;
                w.block(&d.body);
            }
        }
        w.live
    }

    /// The uses of local `name`; `None` when nothing uses it.
    pub(super) fn local(&self, name: &str) -> Option<Uses> {
        self.locals.get(name).copied()
    }

    /// Whether item `item` stores into a place rooted at a local named `name`, not through a `*`.
    pub(super) fn stored(&self, item: ItemId, name: &str) -> bool {
        self.stored
            .get(&item)
            .is_some_and(|names| names.contains(name))
    }

    /// Whether item `item` may write through a reference.
    pub(super) fn through(&self, item: ItemId) -> bool {
        self.through.contains(&item)
    }

    /// The uses of the field of `self` at `position`; `None` when nothing uses it.
    pub(super) fn self_field(&self, position: usize) -> Option<Uses> {
        self.self_fields.get(position).copied()
    }

    fn expr_ix(&self, id: ExprId) -> usize {
        (self.expr_base[id.item.index()] + id.local) as usize
    }

    fn block_ix(&self, id: BlockId) -> usize {
        (self.block_base[id.item.index()] + id.local) as usize
    }

    /// The range live while `e` runs at its parent's level.
    pub(super) fn after_expr(&self, e: &Expr) -> (u32, u32) {
        let i = self.expr_ix(e.id);
        let lo = self.end[i] + 1;
        (lo, self.stop[i].max(lo))
    }

    pub(super) fn after_block(&self, b: &Block) -> (u32, u32) {
        self.block[self.block_ix(b.id)]
    }

    /// Pushes a range onto `stack`, merging it with the enclosing one when they are adjacent.
    pub(super) fn push(stack: &mut Vec<LiveRange>, (lo, hi): (u32, u32)) {
        let top = stack.len().checked_sub(1);
        let r = match stack.last() {
            Some(&t) if t.lo == hi => LiveRange {
                lo,
                hi: t.hi,
                next: t.next,
            },
            _ => LiveRange { lo, hi, next: top },
        };
        stack.push(r);
    }

    /// Whether `uses` has a use anywhere in the ranges of `stack`.
    pub(super) fn used(&self, stack: &[LiveRange], uses: Uses) -> bool {
        let at = &self.uses[uses.0 as usize];
        let mut i = stack.len().checked_sub(1);
        while let Some(k) = i {
            let r = stack[k];
            if r.lo < r.hi {
                let first = at.partition_point(|&p| p < r.lo);
                if at.get(first).is_some_and(|&p| p < r.hi) {
                    return true;
                }
            }
            i = r.next;
        }
        false
    }

    /// Whether local `name` is used anywhere in the ranges of `stack`.
    pub(super) fn local_used(&self, stack: &[LiveRange], name: &str) -> bool {
        self.local(name).is_some_and(|u| self.used(stack, u))
    }
}

struct Walk<'p> {
    live: Liveness,
    next: u32,
    /// The fields `self` has in the unit being numbered.
    fields: &'p [Param],
    /// The children of the nodes being numbered whose parent evaluates after them, innermost
    /// node's last (`kid`), popped once the parent's own position is known.
    kids: Vec<ExprId>,
    /// The child blocks of the expressions being numbered, each with the first position live
    /// in it, popped as `kids` are: once the parent's own position is known, the block's range
    /// runs from there to past it.
    blocks: Vec<(BlockId, u32)>,
}

impl Walk<'_> {
    fn tick(&mut self) -> u32 {
        let p = self.next;
        self.next += 1;
        p
    }

    fn new_uses(&mut self) -> Uses {
        let u = Uses(u32::try_from(self.live.uses.len()).expect("a use slot"));
        self.live.uses.push(Vec::new());
        u
    }

    fn use_at(&mut self, name: &str, at: u32) {
        let u = match self.live.locals.get(name) {
            Some(&u) => u,
            None => {
                let u = self.new_uses();
                self.live.locals.insert(name.to_string(), u);
                u
            }
        };
        self.live.uses[u.0 as usize].push(at);
    }

    fn field_use_at(&mut self, name: &str, at: u32) {
        let Some(i) = field_position(self.fields, name) else {
            return;
        };
        while self.live.self_fields.len() <= i {
            let u = self.new_uses();
            self.live.self_fields.push(u);
        }
        let u = self.live.self_fields[i];
        self.live.uses[u.0 as usize].push(at);
    }

    fn caps_at(&mut self, caps: &[CapArg], at: u32) {
        for c in caps {
            let (CapArgKind::Name(n) | CapArgKind::Region(n, _)) = &c.kind;
            self.use_at(n, at);
        }
    }

    /// Numbers `b`; returns its first position and its own (last) one.
    fn block(&mut self, b: &Block) -> (u32, u32) {
        let start = self.next;
        let kids = self.kids.len();
        for s in &b.stmts {
            let (Stmt::Let { init: e, .. } | Stmt::Expr(e)) = s;
            self.kid(e);
        }
        if let Some(t) = &b.tail {
            self.kid(t);
        }
        let end = self.tick();
        self.stop_kids(kids, end + 1);
        (start, end)
    }

    /// Numbers `e`, a child whose parent evaluates after it.
    fn kid(&mut self, e: &Expr) {
        self.expr(e);
        self.kids.push(e.id);
    }

    /// The children pushed since `from` stop where their parent ends: `stop` is past its own
    /// position.
    fn stop_kids(&mut self, from: usize, stop: u32) {
        for k in from..self.kids.len() {
            let i = self.live.expr_ix(self.kids[k]);
            self.live.stop[i] = stop;
        }
        self.kids.truncate(from);
    }

    /// Numbers a child block; once the parent's own position is known, what the parent runs
    /// after the block is live in it.
    fn child_block(&mut self, b: &Block) {
        self.block(b);
        self.blocks.push((b.id, self.next));
    }

    /// Records a write into `place`: its root local is stored into, unless the path goes through a
    /// reference, which is written through instead.
    fn write_to(&mut self, item: ItemId, mut place: &Expr) {
        loop {
            match &place.kind {
                ExprKind::Var(x) => {
                    self.live.stored.entry(item).or_default().insert(x.clone());
                    return;
                }
                ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => place = b,
                ExprKind::Deref(..) => {
                    self.live.through.insert(item);
                    return;
                }
                _ => return,
            }
        }
    }

    fn expr(&mut self, e: &Expr) {
        let (kids, blocks) = (self.kids.len(), self.blocks.len());
        match &e.kind {
            ExprKind::Assign(place, _)
            | ExprKind::Borrow(Mutability::Mut, place)
            | ExprKind::Match {
                mode: MatchMode::Borrow(Mutability::Mut),
                scrutinee: place,
                ..
            }
            | ExprKind::VariantMatch {
                mutability: Mutability::Mut,
                scrutinee: place,
                ..
            }
            | ExprKind::ReflectMatch {
                mutability: Mutability::Mut,
                scrutinee: place,
                ..
            } => self.write_to(e.id.item, place),
            ExprKind::Call { args, .. }
            | ExprKind::Perform { args, .. }
            | ExprKind::With { args, .. }
                if !args.is_empty() =>
            {
                self.live.through.insert(e.id.item);
            }
            _ => {}
        }
        match &e.kind {
            ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Hole(..)
            | ExprKind::Uninit
            | ExprKind::Const(..) => {}
            ExprKind::Var(_)
            | ExprKind::Discard(_)
            | ExprKind::Forget(_)
            | ExprKind::Cancel(_)
            | ExprKind::Destroy { .. } => {}
            ExprKind::StructLit(_, _, fs) => fs.iter().for_each(|f| self.kid(&f.value)),
            ExprKind::ArrayLit(es) => es.iter().for_each(|x| self.kid(x)),
            ExprKind::New { init, .. } => init.exprs().for_each(|x| self.kid(x)),
            ExprKind::Dyn { closure, .. } => self.kid(closure),
            ExprKind::Field(b, _) => {
                // `self.f` is a use of the field, which `finally` and drop glue track.
                if let Some(f) = self_field(e) {
                    let at = self.tick();
                    let i = self.live.expr_ix(b.id);
                    self.live.end[i] = at;
                    self.field_use_at(f, at);
                } else {
                    self.expr(b);
                }
                self.kids.push(b.id);
            }
            ExprKind::Borrow(_, x)
            | ExprKind::Deref(x, _)
            | ExprKind::Event(x)
            | ExprKind::Resume(_, x)
            | ExprKind::Abort(x) => self.kid(x),
            ExprKind::Call { args, .. } | ExprKind::Perform { args, .. } => {
                args.iter().for_each(|a| self.kid(a))
            }
            ExprKind::Assign(place, rhs) => {
                // The value is evaluated before the place it is stored into.
                self.kid(rhs);
                self.kid(place);
            }
            ExprKind::Binary(_, a, b) => {
                self.kid(a);
                self.kid(b);
            }
            ExprKind::If(c, t, f) => {
                self.kid(c);
                for b in [t, f] {
                    let (_, end) = self.block(b);
                    let i = self.live.block_ix(b.id);
                    self.live.block[i] = (end + 1, end + 1);
                }
            }
            ExprKind::With {
                caps, args, body, ..
            } => {
                args.iter().for_each(|a| self.kid(a));
                let at = self.tick();
                self.caps_at(caps, at);
                self.child_block(body);
            }
            ExprKind::Activate { region: n, body } => {
                let at = self.tick();
                self.use_at(n, at);
                self.child_block(body);
            }
            // The width runs first, then `th` starts the branches.
            ExprKind::Par { cap, n, body, .. } => {
                self.kid(n);
                let at = self.tick();
                self.use_at(cap, at);
                self.child_block(body);
            }
            ExprKind::Loop(_, body) => {
                // The back edge (and `break` out of the loop): every name the body uses, and what
                // the parent evaluates after the loop, is live throughout it, from its first
                // position, which is the program's first for the first unit numbered.
                let (start, _) = self.block(body);
                self.blocks.push((body.id, start));
            }
            // Bounds are evaluated once, before the loop; the body is a loop body.
            ExprKind::For { lo, hi, body, .. } => {
                self.kid(lo);
                self.kid(hi);
                let (start, _) = self.block(body);
                self.blocks.push((body.id, start));
            }
            ExprKind::Block(b)
            | ExprKind::Shield(b)
            | ExprKind::Unsafe(b)
            | ExprKind::Within(_, b) => {
                self.child_block(b);
            }
            // The literal moves the locals its `move(…)` list names; inside, its guards run at
            // the task's start, before the body (R-Held clause 9).
            ExprKind::Closure { body, moves, .. } => {
                for m in moves {
                    let at = self.tick();
                    self.use_at(&m.name, at);
                }
                for m in moves {
                    match &m.guard {
                        Some(Guard::Block(g)) => self.child_block(g),
                        Some(Guard::Canonical(v, _)) => {
                            let at = self.tick();
                            self.use_at(v, at);
                        }
                        None => {}
                    }
                }
                self.child_block(body);
            }
            ExprKind::OnAbort(x, g) => {
                self.kid(x);
                match g {
                    Guard::Block(b) => self.child_block(b),
                    Guard::Canonical(v, _) => {
                        let at = self.tick();
                        self.use_at(v, at);
                    }
                }
            }
            ExprKind::Match {
                scrutinee, arms, ..
            } => {
                self.kid(scrutinee);
                arms.iter().for_each(|a| self.expr(&a.body));
            }
            ExprKind::Return(x) | ExprKind::Break(_, x) => {
                if let Some(x) = x {
                    self.kid(x);
                }
            }
            ExprKind::Continue(_)
            | ExprKind::Reflect(_)
            | ExprKind::ReflectLit { clause: None, .. } => {}
            ExprKind::WithCanon { caps, body, .. } => {
                let at = self.tick();
                self.caps_at(caps, at);
                self.child_block(body);
            }
            // A field loop is a loop, and a reflected literal's field expression its body: the
            // back edge keeps what the body names live throughout.
            ExprKind::FieldLoop { body, .. }
            | ExprKind::ReflectLit {
                clause: Some(FieldClause { value: body, .. }),
                ..
            } => {
                let (start, _) = self.block(body);
                self.blocks.push((body.id, start));
            }
            ExprKind::ReflectField(b, _) => self.kid(b),
            ExprKind::VariantMatch {
                scrutinee,
                then,
                otherwise,
                ..
            } => {
                self.kid(scrutinee);
                self.expr(then);
                self.expr(otherwise);
            }
            ExprKind::ReflectMatch { scrutinee, arm, .. } => {
                self.kid(scrutinee);
                self.expr(arm);
            }
        }
        let end = self.tick();
        let i = self.live.expr_ix(e.id);
        self.live.end[i] = end;
        match &e.kind {
            ExprKind::Var(n) | ExprKind::Discard(n) | ExprKind::Forget(n) | ExprKind::Cancel(n) => {
                self.use_at(n, end)
            }
            ExprKind::Resume(k, _) => self.use_at(k, end),
            ExprKind::Destroy { caps, var } => {
                self.use_at(var, end);
                if let Some(c) = caps {
                    self.caps_at(c, end);
                }
            }
            // The callee and the capabilities are resolved when the call is made, after the
            // arguments: they are live while the arguments run.
            ExprKind::Call { callee, caps, .. } => {
                self.use_at(callee, end);
                self.caps_at(caps, end);
            }
            ExprKind::Perform { cap, .. } => self.use_at(cap, end),
            ExprKind::New { cap, .. } | ExprKind::Dyn { cap, .. } => {
                self.caps_at(std::slice::from_ref(cap), end)
            }
            ExprKind::Deref(_, caps) => self.caps_at(caps, end),
            ExprKind::Unit
            | ExprKind::Int(_)
            | ExprKind::IntLit(..)
            | ExprKind::FloatLit(..)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Str(_)
            | ExprKind::ByteStr(_)
            | ExprKind::Hole(..)
            | ExprKind::Uninit
            | ExprKind::Const(..)
            | ExprKind::StructLit(..)
            | ExprKind::ArrayLit(_)
            | ExprKind::Field(..)
            | ExprKind::Borrow(..)
            | ExprKind::Event(_)
            | ExprKind::Abort(_)
            | ExprKind::Assign(..)
            | ExprKind::Binary(..)
            | ExprKind::If(..)
            | ExprKind::With { .. }
            | ExprKind::Activate { .. }
            | ExprKind::Par { .. }
            | ExprKind::Loop(..)
            | ExprKind::For { .. }
            | ExprKind::Block(_)
            | ExprKind::Shield(_)
            | ExprKind::Within(..)
            | ExprKind::Unsafe(_)
            | ExprKind::Closure { .. }
            | ExprKind::OnAbort(..)
            | ExprKind::Match { .. }
            | ExprKind::Return(_)
            | ExprKind::Break(..)
            | ExprKind::Continue(_)
            | ExprKind::WithCanon { .. }
            | ExprKind::FieldLoop { .. }
            | ExprKind::ReflectField(..)
            | ExprKind::Reflect(_)
            | ExprKind::VariantMatch { .. }
            | ExprKind::ReflectLit { .. }
            | ExprKind::ReflectMatch { .. } => {}
        }
        self.stop_kids(kids, end + 1);
        for k in blocks..self.blocks.len() {
            let (b, lo) = self.blocks[k];
            let i = self.live.block_ix(b);
            self.live.block[i] = (lo, self.next);
        }
        self.blocks.truncate(blocks);
    }
}
