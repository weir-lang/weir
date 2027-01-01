//! The step that starts an expression (`Mode::Eval`): each form pushes the frame its operands
//! return to (`frames.rs`) or ends at once; a call resolves its callee here. A leaf's step
//! (`Leaf`) a frame may take in its own turn (`M::fused`).

use super::*;

/// An expression whose step makes a value and touches no frame: a literal, or a variable read.
#[derive(Clone, Copy)]
pub(super) enum Leaf<'p> {
    Unit,
    /// An unsuffixed integer, at the width the checker gave it (`M::unsuffixed`).
    Int(u64),
    Fixed(IntTy, u64),
    Bool(bool),
    Char(char),
    Str(&'p str),
    Var(&'p str),
}

/// Whether place `e` goes through a `*[pa] g` with its `Panic` written (R-GenCheck clause 6).
fn names_gen_panic(mut e: &Expr) -> bool {
    loop {
        e = match &e.kind {
            ExprKind::Field(b, _) | ExprKind::ReflectField(b, _) => b,
            ExprKind::Deref(b, caps) if caps.is_empty() => b,
            ExprKind::Deref(..) => return true,
            _ => return false,
        };
    }
}

impl<'p> Leaf<'p> {
    /// `e` as a leaf, if it is one: the same reading `M::eval` gives it.
    #[inline]
    pub(super) fn of(e: &'p Expr) -> Option<Leaf<'p>> {
        Some(match &e.kind {
            ExprKind::Unit => Leaf::Unit,
            ExprKind::Int(n) => Leaf::Int(*n as u64),
            ExprKind::IntLit(n, Some(it)) => Leaf::Fixed(*it, *n),
            ExprKind::IntLit(n, None) => Leaf::Int(*n),
            ExprKind::Bool(b) => Leaf::Bool(*b),
            ExprKind::Char(c) => Leaf::Char(*c),
            ExprKind::Str(s) => Leaf::Str(s),
            ExprKind::Var(x) => Leaf::Var(x),
            _ => return None,
        })
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The value leaf `e` makes.
    fn leaf_value(&mut self, e: &'p Expr, leaf: Leaf<'p>, env: &Env<'p>) -> R<Value<'p>> {
        Ok(match leaf {
            Leaf::Unit => Value::Unit,
            Leaf::Int(n) => self.unsuffixed(e, n),
            Leaf::Fixed(it, n) => Value::Fixed(it, it.wrap(n as i128)),
            Leaf::Bool(b) => Value::Bool(b),
            Leaf::Char(c) => Value::Char(c),
            Leaf::Str(s) => Value::Str(s.into()),
            Leaf::Var(x) => self.read_var(env, x)?,
        })
    }

    fn leaf(&mut self, e: &'p Expr, leaf: Leaf<'p>, env: &Env<'p>) -> R<Mode<'p>> {
        Ok(Mode::Ret(self.leaf_value(e, leaf, env)?))
    }

    /// Operand `e`'s value, when the running turn can take its steps as their own turns would:
    /// a leaf, a binary operator on two leaves (`fused_bin`), or a panicking arithmetic built-in
    /// on two leaves (`fused_call`). Each step pays its fuel and leaves `span` and `cur_expr` as
    /// its own turn would, and the memory checks of the turns that would return the values are
    /// made. `None`: the caller hands `e` to a turn of its own.
    pub(super) fn fused(
        &mut self,
        e: &'p Expr,
        env: &Env<'p>,
        above: usize,
    ) -> R<Option<Value<'p>>> {
        match &e.kind {
            ExprKind::Binary(op, a, b) => self.fused_bin(e, *op, (a, b), env, above),
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => self.fused_call(e, callee, (targs, caps, args), env, above),
            _ => {
                let Some(leaf) = Leaf::of(e) else {
                    return Ok(None);
                };
                if !self.fusing(1, above) {
                    return Ok(None);
                }
                self.leaf_step(e, leaf, env).map(Some)
            }
        }
    }

    /// Whether the running turn can take `steps` more steps as their own turns would: the
    /// machine fuses, no free is owed, and the checks of each of those turns pass: fuel for
    /// every step, memory, and the frames, counting the `above` ones the plain machine would
    /// hold meanwhile.
    fn fusing(&self, steps: u64, above: usize) -> bool {
        self.stepping == Steps::Fused
            && self.left.fuel >= steps
            && self.mem <= MAX_MEMORY
            && self.owing.is_none()
            && self.k.len() + above <= self.max_frames()
    }

    /// Leaf `e`'s step, and the memory check of the turn that would return its value.
    fn leaf_step(&mut self, e: &'p Expr, leaf: Leaf<'p>, env: &Env<'p>) -> R<Value<'p>> {
        self.tick()?;
        self.span = e.span;
        self.cur_expr = Some(e);
        let v = self.leaf_value(e, leaf, env)?;
        self.within_memory()?;
        Ok(v)
    }

    /// `a op b` (`e`) on two leaves: its step, then its operands' as `bin_rhs` takes them, with
    /// the `K::BinR`, then `K::BinL`, the plain machine holds meanwhile counted.
    fn fused_bin(
        &mut self,
        e: &'p Expr,
        op: BinOp,
        (a, b): (&'p Expr, &'p Expr),
        env: &Env<'p>,
        above: usize,
    ) -> R<Option<Value<'p>>> {
        let (Some(la), Some(lb)) = (Leaf::of(a), Leaf::of(b)) else {
            return Ok(None);
        };
        if !self.fusing(3, above + 1) {
            return Ok(None);
        }
        self.tick()?;
        self.span = e.span;
        self.cur_expr = Some(e);
        let x = self.leaf_step(a, la, env)?;
        frames::number_operand(&x)?;
        let y = self.leaf_step(b, lb, env)?;
        let v = self.bin(op, x, y)?;
        self.within_memory()?;
        Ok(Some(v))
    }

    /// `add[p](a, b)` and kin (`arith::scalar_arith`, which takes no other built-in) on two
    /// leaves (`e`), when `p` is a capability and the leaves' values are read beforehand
    /// (`leaf_known`) and give a value: the call's step and its operands', leaving what
    /// `M::builtin` and `M::then` leave, with the call's `K::Args` counted. A call that would
    /// panic, or whose operands are not two such integers, takes its own turns.
    fn fused_call(
        &mut self,
        e: &'p Expr,
        callee: &'p str,
        (targs, caps, args): (&'p [(Ty, Span)], &'p [CapArg], &'p [Expr]),
        env: &Env<'p>,
        above: usize,
    ) -> R<Option<Value<'p>>> {
        let ([], [cap], [a, b]) = (targs, caps, args) else {
            return Ok(None);
        };
        let (CapArgKind::Name(cap), Some(la), Some(lb)) = (&cap.kind, Leaf::of(a), Leaf::of(b))
        else {
            return Ok(None);
        };
        if !self.fusing(3, above + 1) {
            return Ok(None);
        }
        let (Callee::Builtin(name, _), _) = self.prep.callee(self.idx, e, callee) else {
            return Ok(None);
        };
        if !matches!(lookup(env, cap), Some(Bind::Cap(_))) {
            return Ok(None);
        }
        let (Some(x), Some(y)) = (self.leaf_known(a, la, env), self.leaf_known(b, lb, env)) else {
            return Ok(None);
        };
        let Some(Ok(v)) = arith::scalar_arith(name, &[x, y]) else {
            return Ok(None);
        };
        self.pay(3)?;
        self.effects += 1;
        self.span = e.span;
        self.cur_expr = Some(b);
        self.point = Some(e);
        self.via.set(alias::UNKNOWN);
        Ok(Some(v))
    }

    /// The value leaf `e`'s step makes, when that step does nothing else the run sees: a
    /// number, `Bool`, `char` or `()` literal, or a scalar a local holds (`M::scalar_cell`).
    fn leaf_known(&self, e: &'p Expr, leaf: Leaf<'p>, env: &Env<'p>) -> Option<Value<'p>> {
        match leaf {
            Leaf::Unit => Some(Value::Unit),
            Leaf::Int(n) => Some(self.unsuffixed(e, n)),
            Leaf::Fixed(it, n) => Some(Value::Fixed(it, it.wrap(n as i128))),
            Leaf::Bool(b) => Some(Value::Bool(b)),
            Leaf::Char(c) => Some(Value::Char(c)),
            Leaf::Str(_) => None,
            Leaf::Var(x) => match lookup(env, x) {
                Some(Bind::Cell(c)) => self.scalar_cell(c),
                _ => None,
            },
        }
    }

    pub(super) fn eval(&mut self, e: &'p Expr, env: Env<'p>) -> R<Mode<'p>> {
        Ok(match &e.kind {
            ExprKind::Unit => self.leaf(e, Leaf::Unit, &env)?,
            ExprKind::Int(n) => self.leaf(e, Leaf::Int(*n as u64), &env)?,
            ExprKind::IntLit(n, Some(it)) => self.leaf(e, Leaf::Fixed(*it, *n), &env)?,
            ExprKind::IntLit(n, None) => self.leaf(e, Leaf::Int(*n), &env)?,
            ExprKind::FloatLit(s, t) => Mode::Ret(self.float_lit(e, s, *t)?),
            ExprKind::Bool(b) => self.leaf(e, Leaf::Bool(*b), &env)?,
            ExprKind::Char(c) => self.leaf(e, Leaf::Char(*c), &env)?,
            ExprKind::Str(s) => self.leaf(e, Leaf::Str(s), &env)?,
            ExprKind::ByteStr(b) => Mode::Ret(self.static_bytes(b)),
            ExprKind::Var(x) => self.leaf(e, Leaf::Var(x), &env)?,
            ExprKind::Const(_, Some(v)) => Mode::Ret(self.thaw(&v.ty, &v.value)?),
            ExprKind::Const(c, None) => return ill(format!("`{c}` has no value")),
            ExprKind::Hole(h, _) => return ill(format!("reached the hole `?{h}`")),
            ExprKind::Uninit => return ill("`uninit` is only the initialiser of a `let`"),
            ExprKind::ArrayLit(es) => self.args(e, Operands::Exprs(es), env, Then::Array)?,
            ExprKind::StructLit(n, targs, fields) => {
                let Some(s) = self.idx.struct_decl(n) else {
                    return ill(format!("no struct `{n}`"));
                };
                let targs = self.inst_targs(n, &s.tparams, targs, &env)?;
                let slots = self.prep.slots(e, s, fields)?;
                let lit = NewLit::Struct(s, targs, slots);
                self.args(e, Operands::Fields(fields), env, Then::Lit(lit))?
            }
            ExprKind::New {
                cap,
                name,
                targs,
                init,
            } => {
                let i = self.cap_arg(&env, cap)?;
                let (lit, ops) = match init {
                    NewInit::Struct(fields) => {
                        let Some(s) = self.idx.struct_decl(name) else {
                            return ill(format!("no struct `{name}`"));
                        };
                        let targs = self.inst_targs(name, &s.tparams, targs, &env)?;
                        let slots = self.prep.slots(e, s, fields)?;
                        (NewLit::Struct(s, targs, slots), Operands::Fields(fields))
                    }
                    NewInit::Variant(args) => {
                        let Some((e, v)) = self.idx.variant(name) else {
                            return ill(format!("no variant `{name}`"));
                        };
                        let args = args.as_deref().unwrap_or(&[]);
                        if args.len() != v.fields.len() {
                            return ill(format!(
                                "variant `{name}` takes {} arguments, given {}",
                                v.fields.len(),
                                args.len()
                            ));
                        }
                        let targs = self.inst_targs(name, &e.tparams, targs, &env)?;
                        (NewLit::Variant(e, v, targs), Operands::Exprs(args))
                    }
                    NewInit::Value(x) => {
                        (NewLit::Value, Operands::Exprs(std::slice::from_ref(&**x)))
                    }
                };
                self.args(e, ops, env, Then::New(lit, i))?
            }
            ExprKind::Field(b, f) if !b.is_place() => {
                self.k.push(K::Project { field: f, at: e });
                Mode::Eval(b, env)
            }
            ExprKind::Field(..) | ExprKind::Deref(..) | ExprKind::ReflectField(..) => {
                if let Some(m) = self.gen_guard(e, &env, &mut None)? {
                    return Ok(m);
                }
                let p = self.place(e, &env)?;
                Mode::Ret(self.read(&p)?)
            }
            ExprKind::Borrow(write, x) => {
                // `&*(*[pa] g).r` reads `g`'s node: a stale one raises on `pa`.
                if names_gen_panic(x)
                    && let Some(m) = self.gen_guard(x, &env, &mut None)?
                {
                    return Ok(m);
                }
                // A constant (W-Const clause 8) is no place, but a variant without fields is
                // written as one: a name no local has.
                let p = match x.is_place() || !self.idx.is_static(x) {
                    true => match self.place(x, &env) {
                        Err(_) if self.idx.is_static(x) => self.static_place(x, &env)?,
                        p => p?,
                    },
                    false => self.static_place(x, &env)?,
                };
                Mode::Ret(self.borrow(p, write.is_mut())?)
            }
            ExprKind::Assign(p, rhs) => match self.fused(rhs, &env, 1)? {
                Some(v) => self.assign(p, &env, e, v)?,
                None => {
                    self.k.push(K::Assign {
                        place: p,
                        env: env.clone(),
                        at: e,
                    });
                    Mode::Eval(rhs, env)
                }
            },
            ExprKind::Call {
                callee,
                targs,
                caps,
                args,
            } => self.call(e, callee, targs, caps, args, env)?,
            ExprKind::Perform { cap, op, args } => {
                let i = self.cap(&env, cap)?;
                self.args(e, Operands::Exprs(args), env, Then::Perform(i, op, e))?
            }
            ExprKind::If(c, t, el) => match self.fused(c, &env, 1)? {
                Some(v) => self.branch(v, t, el, env)?,
                None => {
                    self.k.push(K::If {
                        t,
                        e: el,
                        env: env.clone(),
                    });
                    Mode::Eval(c, env)
                }
            },
            ExprKind::With {
                cap,
                handler,
                targs,
                caps,
                args,
                body,
                ..
            } => {
                let Some(decl) = self.idx.handler(handler) else {
                    return ill(format!("no handler `{handler}`"));
                };
                let targs = self.inst_targs(handler, &decl.tparams, targs, &env)?;
                if decl.caps.len() != caps.len() || decl.fields.len() != args.len() {
                    return ill(format!(
                        "`{handler}` takes {} capabilities and {} fields",
                        decl.caps.len(),
                        decl.fields.len()
                    ));
                }
                let caps = self.cap_args(&env, caps)?;
                let then = Then::With {
                    decl,
                    targs,
                    cap,
                    caps,
                    body,
                };
                self.args(e, Operands::Exprs(args), env, then)?
            }
            ExprKind::Activate { region, body } => {
                let r = self.region_named(&env, region)?;
                let env = push(&env, Entry::Active(r));
                self.block(body, env)
            }
            ExprKind::Discard(x) => {
                let v = self.take_var(&env, x)?;
                self.discarded(x, &v)?;
                let boxed = v.object().filter(|&o| self.objs[o].boxed);
                self.give_up(x, v)?;
                // A consumer takes a value moved out of its box (`unbox`), which frees the block.
                if let Some(o) = boxed {
                    let ty = self.objs[o].kind.name();
                    return viol(
                        Monitor::ExplicitDrop,
                        format!("`{x}: {ty}` is discarded in its box, whose block is never freed"),
                    );
                }
                Mode::Ret(Value::Unit)
            }
            ExprKind::Forget(x) => {
                if let Some(Bind::Cell(_)) = lookup(&env, x) {
                    let v = self.take_var(&env, x)?;
                    self.give_up(x, v)?;
                }
                Mode::Ret(Value::Unit)
            }
            ExprKind::Destroy { caps, var } => {
                let v = self.take_var(&env, var)?;
                self.point = Some(e);
                let explicit = (caps.as_ref())
                    .map(|c| self.cap_args(&env, c).map(|ids| ids.to_vec()))
                    .transpose()?;
                self.destroy(v, destroy_caps(env, explicit))?
            }
            ExprKind::Event(x) => {
                self.k.push(K::Event);
                Mode::Eval(x, env)
            }
            ExprKind::Loop(label, body) => {
                self.k.push(K::Loop {
                    label: label.as_deref(),
                    body,
                    env: env.clone(),
                });
                self.block(body, env)
            }
            ExprKind::For { lo, .. } => {
                self.k.push(K::ForBounds {
                    e,
                    env: env.clone(),
                    lo: None,
                });
                Mode::Eval(lo, env)
            }
            ExprKind::Block(b) => self.block(b, env),
            ExprKind::Unsafe(b) => self.block(b, env),
            ExprKind::Within(written, b) => {
                let bound = self.bounded(None, written);
                self.k.push(K::Within(bound));
                self.block(b, env)
            }
            ExprKind::Shield(b) => {
                self.k.push(K::Shield);
                self.block(b, env)
            }
            ExprKind::Par { n, .. } => {
                self.k.push(K::ParWidth {
                    e,
                    env: env.clone(),
                });
                Mode::Eval(n, env)
            }
            ExprKind::OnAbort(x, guard) => {
                self.k.push(K::Guard {
                    guard,
                    env: env.clone(),
                    x,
                });
                Mode::Eval(x, env)
            }
            ExprKind::Dyn { cap, closure, .. } => {
                let ExprKind::Closure {
                    rparams,
                    caps,
                    params,
                    ret,
                    body,
                    ..
                } = &closure.kind
                else {
                    return ill("`dyn[c]` boxes a closure literal");
                };
                let i = self.cap_arg(&env, cap)?;
                // The captures are copied, or moved, into the box's own cells (R-Dyn clause 3).
                let mut inner = env.clone();
                let mut boxes = Vec::new();
                let mut held = 0;
                for n in crate::check::dyn_capture_names(caps, params, body) {
                    let Some(Bind::Cell(c)) = lookup(&env, n) else {
                        continue;
                    };
                    if matches!(self.cell_val(c), Ok(Value::Uninit(_)) | Err(_)) {
                        continue;
                    }
                    let v = self.read_var(&env, n)?;
                    if let Value::Obj(o) = v
                        && matches!(self.objs[o].kind, ObjKind::Dyn)
                    {
                        boxes.push(v.clone());
                    }
                    let nc = self.new_cell(n, v);
                    inner = bind(&inner, n, Bind::Cell(nc));
                    held += 1;
                }
                // The block native code allocates: the literal's number, then each capture at
                // the type the checker gave it; an unchecked run, with no types, takes a word
                // per capture.
                let (size, align) = match self.idx.dyn_captures(closure) {
                    Some(ts) => {
                        let ts: Vec<_> = ts.iter().map(|t| subst_ty_env(t, &env)).collect();
                        self.idx.dyn_layout(ts.iter().map(|t| &**t))
                    }
                    None => self.idx.dyn_layout(std::iter::repeat_n(&Ty::Error, held)),
                };
                let cl = Shared::new(Closure {
                    caps,
                    params,
                    body,
                    rparams,
                    ret,
                    env: inner,
                    made_in: None,
                    held: None,
                    foreign: self.in_foreign(),
                    envelope: Some(self.prep.dyn_envelope(self.idx, closure, caps)),
                });
                let lit = NewLit::Dyn(cl, (size, align));
                self.then(e, Then::New(lit, i), Vals::from(boxes), env)?
            }
            ExprKind::Closure {
                rparams,
                caps,
                params,
                ret,
                body,
                moves,
            } => {
                let made_in = self.walk.as_ref().and_then(|_| self.activation_scope());
                // A `move(…)` list moves each value out of its local into a cell of the task
                // the literal becomes (R-Held clause 4).
                let mut env = env;
                let mut cells = Vec::with_capacity(moves.len());
                for m in moves {
                    let v = self.take_var(&env, &m.name)?;
                    let c = self.new_cell(&m.name, v);
                    env = bind(&env, &m.name, Bind::Cell(c));
                    cells.push((c, m));
                }
                let held = (!cells.is_empty()).then(|| Held {
                    lit: self.helds.push(Moves::Literal),
                    at: e,
                    cells: cells.into(),
                });
                Mode::Ret(Value::Closure(Shared::new(Closure {
                    caps,
                    params,
                    body,
                    rparams,
                    ret,
                    env,
                    made_in,
                    held,
                    foreign: self.in_foreign(),
                    envelope: None,
                })))
            }
            ExprKind::Binary(op, a, b) => match self.fused(a, &env, 1)? {
                Some(v) => self.bin_rhs(*op, v, b, env)?,
                None => {
                    self.k.push(K::BinR {
                        op: *op,
                        rhs: b,
                        env: env.clone(),
                    });
                    Mode::Eval(a, env)
                }
            },
            ExprKind::Resume(k, v) => {
                self.k.push(K::Resume {
                    k,
                    env: env.clone(),
                    at: e,
                });
                Mode::Eval(v, env)
            }
            ExprKind::Cancel(k) => {
                let c = self.take_cont(&env, k)?;
                // A group's join is a `linear` clause's, readied from a table that may hand it
                // out as `once` (R-Device clause 15).
                if self.conts[c].joined {
                    return Err(Stop::Halt("cancel of a group's join".into()));
                }
                self.point = Some(e);
                self.drive_cont(c, None, e)?
            }
            ExprKind::Abort(v) => {
                let Some(Bind::SelfInst(inst)) = lookup(&env, "self") else {
                    return ill("`abort` outside a clause");
                };
                self.k.push(K::Abort { inst, at: e });
                Mode::Eval(v, env)
            }
            ExprKind::Match {
                mode,
                scrutinee,
                arms,
            } => self.eval_match(e, *mode, scrutinee, arms, env)?,
            ExprKind::Return(Some(v)) => {
                self.k.push(K::ExitVal(ValExit::Return, e));
                Mode::Eval(v, env)
            }
            ExprKind::Return(None) => {
                self.point = Some(e);
                Mode::Exit(Box::new(Exit::Return(Value::Unit)))
            }
            ExprKind::Break(l, Some(v)) => {
                self.k.push(K::ExitVal(ValExit::Break(l.as_deref()), e));
                Mode::Eval(v, env)
            }
            ExprKind::Break(l, None) => {
                self.point = Some(e);
                Mode::Exit(Box::new(Exit::Break(l.as_deref(), Value::Unit)))
            }
            ExprKind::Continue(l) => {
                self.point = Some(e);
                Mode::Exit(Box::new(Exit::Continue(l.as_deref())))
            }
            ExprKind::WithCanon {
                cap,
                effect,
                targs,
                caps,
                body,
                ..
            } => {
                let args: Vec<Ty> = (targs.iter())
                    .map(|(t, _)| subst_ty_env(t, &env).into_owned())
                    .collect();
                let row = self.cap_args(&env, caps)?;
                self.point = Some(e);
                let installed = (targs.iter())
                    .any(|(t, _)| self.names_region_in(t, &identity::env_targ(&env)))
                    .then(|| targs.iter().map(|(t, _)| self.resolved(&env, t)).collect());
                let i = self.install_canon(effect, &args, &row, 0, installed)?;
                self.block(body, bind(&env, cap, Bind::Cap(i)))
            }
            ExprKind::FieldLoop {
                var, domain, body, ..
            } => {
                let items = self.loop_items(domain, &env)?;
                self.field_iter(var, items, 0, body, env)?
            }
            ExprKind::Reflect(q) => Mode::Ret(match q {
                ReflectQuery::Name(b) => {
                    let r = refl(&env, b)?;
                    let name = r.field().map_or(&r.variant.shown, |f| &f.name);
                    Value::Str(name.as_str().into())
                }
                ReflectQuery::Index(b) => {
                    let r = refl(&env, b)?;
                    let index = r.field().map_or(r.variant.index, |f| f.index);
                    Value::Fixed(IntTy::Usize, index as i128)
                }
                ReflectQuery::TypeName(t, _) => {
                    Value::Str(self.idx.type_name(&subst_ty_env(t, &env)).into())
                }
            }),
            ExprKind::VariantMatch {
                mutability,
                scrutinee,
                variant,
                binder,
                then,
                otherwise,
                ..
            } => {
                let binder = binder.as_ref().map(|(b, _)| b.as_str());
                let arms = (&**then, &**otherwise);
                self.variant_match(*mutability, scrutinee, variant, binder, arms, env)?
            }
            ExprKind::ReflectLit { domain, clause } => {
                let items = self.loop_items(domain, &env)?;
                let lit = self.reflect_lit(domain, &env)?;
                match clause {
                    Some(c) => {
                        self.lit_iter(&c.field, items, Vec::new(), &c.value, env, Box::new(lit))?
                    }
                    // `[v] {}`: a variant with no payload field, which evaluates nothing.
                    None if items.is_empty() => {
                        Mode::Ret(Value::Obj(self.new_lit_obj(lit, Vec::new())))
                    }
                    None => return ill("`[v] {}` of a variant with a payload field"),
                }
            }
            ExprKind::ReflectMatch {
                mutability,
                scrutinee,
                variant,
                binder,
                arm,
                ..
            } => {
                let binder = binder.as_ref().map(|(b, _)| b.as_str());
                self.reflect_match(*mutability, scrutinee, variant, binder, arm, env)?
            }
        })
    }

    fn call(
        &mut self,
        e: &'p Expr,
        callee: &'p str,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        // A call of a built-in's name is the built-in whatever binder is in scope (syntax.md
        // "Built-ins"); any other name a local holds is that closure.
        let prep = self.prep;
        let (resolved, frame) = prep.callee(self.idx, e, callee);
        if !matches!(resolved, Callee::Builtin(..))
            && let Some(Bind::Cell(c)) = lookup(&env, callee)
        {
            let (cl, boxed) = match self.cell_val(c)? {
                Value::Closure(cl) => (cl, None),
                v @ (Value::Obj(_) | Value::Ref(..)) => {
                    let (cl, o) = self.dyn_closure(v)?;
                    (cl, Some(o))
                }
                _ => return ill(format!("`{callee}` is not callable")),
            };
            let inline = boxed.is_none() && self.runs_inline(&cl, e);
            let ids = self.cap_args(&env, caps)?;
            return self.args(
                e,
                Operands::Exprs(args),
                env,
                Then::Closure(cl, ids, inline, frame, boxed),
            );
        }
        match resolved {
            Callee::Builtin(b, spec) => {
                if !spec.admits(args.len()) {
                    return ill(format!("`{callee}` takes {} arguments", spec.arity_text()));
                }
                self.builtin(b, &spec, targs, caps, args, env, e)
            }
            Callee::Extern(x) => {
                if !targs.is_empty() {
                    return ill("extern functions take no type arguments");
                }
                self.args(e, Operands::Exprs(args), env, Then::Extern(x))
            }
            Callee::Variant(en, v) => {
                let targs = self.inst_targs(&en.name, &en.tparams, targs, &env)?;
                if !caps.is_empty() {
                    return ill(format!("variant `{callee}` takes no capabilities"));
                }
                if args.len() != v.fields.len() {
                    return ill(format!(
                        "variant `{callee}` takes {} arguments, given {}",
                        v.fields.len(),
                        args.len()
                    ));
                }
                let lit = NewLit::Variant(en, v, targs);
                self.args(e, Operands::Exprs(args), env, Then::Lit(lit))
            }
            Callee::Fn(f) => {
                let targs = self.inst_targs(callee, &f.tparams, targs, &env)?;
                let ids = self.cap_args(&env, caps)?;
                let canon = |i: usize, h: &str| matches!(self.insts[ids[i]].kind, InstKind::User { decl, .. } if decl.name == h);
                let (f, targs) = (self.idx.overridden_by(f, &targs, canon)).unwrap_or((f, targs));
                self.args(
                    e,
                    Operands::Exprs(args),
                    env,
                    Then::Fn(f, targs, ids, frame),
                )
            }
            Callee::Unknown => ill(format!("no function `{callee}`")),
        }
    }

    /// The type arguments a use of generic item `what` gives, checked against its non-region
    /// type parameters and substituted under `env`.
    fn inst_targs(
        &self,
        what: &str,
        tparams: &[TypeParam],
        targs: &[(Ty, Span)],
        env: &Env<'_>,
    ) -> R<Vec<Ty>> {
        let nt = TypeParam::types(tparams).count();
        if nt != targs.len() {
            return ill(format!(
                "`{what}` takes {nt} type arguments, given {}",
                targs.len()
            ));
        }
        // Each region a type argument names is resolved here, where it is written, so the
        // callee reads it in the caller's regions (`region-identity`).
        Ok((targs.iter())
            .map(|(t, _)| match self.names_region(t) {
                true => self.resolved(env, t),
                false => subst_ty_env(t, env).into_owned(),
            })
            .collect())
    }
}

#[cfg(test)]
mod tests {
    use super::super::run::{Forced, Ran, Setup};
    use super::*;

    /// What watches a run besides its result (`Setup`).
    #[derive(Clone, Copy, Debug)]
    enum Observer {
        Nothing,
        Sink,
        Walk,
        Sleep,
    }

    /// The turns `main` of `src` takes under `limits`, each a call of `M::drive`'s hook (where a
    /// checkpoint may be taken), with its runs prepared to take steps as `steps` says and
    /// watched by `by`, and its result and the fuel it spent.
    fn turns(src: &str, steps: Steps, limits: Limits, by: Observer) -> (usize, String) {
        let an = crate::Analysis::new("turns.w", src);
        let idx = an.accepted().expect("the program is accepted");
        let prep = Prepared {
            steps,
            ..Prepared::new(&idx, "main")
        };
        let mut sink = |_: &Step<'_>| {};
        let mut walk = crate::conform::Walk::default();
        let mut sleep = Vec::new();
        let mut setup = Setup::of(Forced::Made(&[]));
        match by {
            Observer::Nothing => {}
            Observer::Sink => setup.sink = Some(&mut sink),
            Observer::Walk => setup.walk = Some(&mut walk),
            Observer::Sleep => setup.sleep = Some(&mut sleep),
        }
        let (mut m, mode) = M::start(&idx, &prep, limits, setup);
        let mut n = 0;
        let r = mode.and_then(|mode| m.run(mode, |_, _| n += 1));
        let path = m.finish(r, limits);
        let Ran::Path(run) = path.ran else {
            panic!("a run with no earlier path to sleep on is a path");
        };
        (n, format!("{run:?}, fuel {}", path.fuel))
    }

    /// Leaves, a binary operator on two leaves, and arithmetic built-ins on two leaves, an
    /// `Int` pair and a `u8` one, then a panic the last `add` takes its own turns to reach.
    const SRC: &str = "fn f[p: Panic](a: Int, b: Int) -> Int { add[p](a, b) }
fn r[p: Panic](n: Int) -> Int { if n < 1 { 0 } else { f[p](r[p](n -% 1), 1) } }
fn main[p: Panic]() -> Int { let x = 1; let y = f[p](x, 2); if y < 4 { x = add[p](y, 0); } else { }; y; let w = 3u8; let v = add[p](w, 4u8); let c = false; let z = if c { x } else { r[p](y) }; add[p](z, 9223372036854775807) }
";

    /// Fused steps take a leaf operand's step and the step returning its value in the turn
    /// before them: a call's, a binary operator's, an `if`'s and an assignment's leaves, a
    /// statement's and a tail's; and a binary operator or an arithmetic built-in on two leaves
    /// with them. The run and the fuel it spends are the same, at its end and wherever its fuel
    /// or its frames run out; where the next steps would need more than is left, it takes the
    /// plain machine's turns.
    #[test]
    fn fused_steps_take_fewer_turns_to_the_same_run() {
        let at = |limits| {
            let fused = turns(SRC, Steps::Fused, limits, Observer::Nothing);
            let plain = turns(SRC, Steps::Plain, limits, Observer::Nothing);
            assert_eq!(fused.1, plain.1, "{limits:?}");
            (fused.0, plain.0)
        };
        let fuel = |fuel| Limits {
            fuel,
            ..Limits::DEFAULT
        };
        let depth = |depth| Limits {
            depth,
            ..Limits::DEFAULT
        };
        assert_eq!(at(Limits::DEFAULT), (54, 166));
        let cut: Vec<_> = (1..28).map(|f| at(fuel(f))).collect();
        let plain_cut = [
            4, 5, 7, 10, 11, 13, 18, 19, 20, 22, 26, 27, 28, 30, 35, 37, 39, 40, 42, 45, 47, 48,
            51, 52, 55, 56, 57,
        ];
        // More fuel can take fewer turns: a fused shape takes its three steps only with all three.
        let fused_cut = [
            2, 3, 3, 4, 5, 5, 6, 7, 8, 8, 8, 9, 10, 10, 11, 11, 11, 12, 12, 11, 11, 12, 13, 14, 15,
            16, 17,
        ];
        assert_eq!(
            cut,
            fused_cut.into_iter().zip(plain_cut).collect::<Vec<_>>()
        );
        // Depth 1 holds 16 frames, fewer than `r`'s recursion needs: both stop inside it.
        let deep: Vec<_> = (1..4).map(|d| at(depth(d))).collect();
        assert_eq!(deep, [(29, 99), (54, 166), (54, 166)]);
    }

    /// Each leaf a fused step takes, `()`, a `char`, a string and an unsuffixed literal past
    /// `i64` among them, and each arithmetic built-in on two leaves (`arith::scalar_arith`): the
    /// fused machine takes each in the turn that asks for its value, to the plain machine's run
    /// and fuel.
    #[test]
    fn each_leaf_and_arithmetic_built_in_is_fused() {
        let src = "fn main[p: Panic]() -> Int { let u = (); let c = 'c'; let s = \"s\"; let b: u64 = 18446744073709551615; let d = sub[p](9, 1); let m = mul[p](d, 3); let q = div[p](m, 4); rem[p](q, 5) }
";
        let fused = turns(src, Steps::Fused, Limits::DEFAULT, Observer::Nothing);
        let plain = turns(src, Steps::Plain, Limits::DEFAULT, Observer::Nothing);
        assert_eq!(fused.1, plain.1);
        assert_eq!((fused.0, plain.0), (3, 35));
    }

    /// A fused call counts the `K::Args` frame the plain machine would push for it: where that
    /// frame is one past the frames the depth bound holds, the fused run stops where the plain
    /// one does. `g`'s recursion takes three frames a level and its last call's frame sits
    /// under three operators, so some level count at each of three bounds puts it on the edge.
    #[test]
    fn a_fused_call_counts_its_frame_at_the_depth_bound() {
        let mut first_ends = Vec::new();
        for depth in 1..=3 {
            let mut ends = None;
            for n in 0..=16 {
                let src = format!(
                    "fn g[p: Panic](n: Int) -> Int {{ if n < 1 {{ ((add[p](1, 2) +% 0) +% 0) +% 0 }} else {{ g[p](n -% 1) }} }}
fn main[p: Panic]() -> Int {{ g[p]({n}) }}
"
                );
                let limits = Limits {
                    depth,
                    ..Limits::DEFAULT
                };
                let fused = turns(&src, Steps::Fused, limits, Observer::Nothing);
                let plain = turns(&src, Steps::Plain, limits, Observer::Nothing);
                assert_eq!(fused.1, plain.1, "depth {depth}, {n} levels");
                let stopped = fused.1.contains("Depth");
                assert!(stopped || ends.is_none(), "depth {depth}, {n} levels");
                if stopped && ends.is_none() {
                    ends = Some(n);
                }
            }
            first_ends.push(ends);
        }
        // Each bound stops the recursion from some level count on.
        assert_eq!(first_ends, [Some(3), Some(8), Some(14)]);
    }

    /// A run watched by a step sink, a conformance walk or sleep sets takes the plain machine's
    /// turns (`M::new`'s `observed`), whatever its `Prepared` asks: each watches every step.
    #[test]
    fn an_observed_run_takes_a_turn_a_step() {
        let plain = turns(SRC, Steps::Plain, Limits::DEFAULT, Observer::Nothing);
        for by in [Observer::Sink, Observer::Walk, Observer::Sleep] {
            let fused = turns(SRC, Steps::Fused, Limits::DEFAULT, by);
            assert_eq!(fused, plain, "{by:?}");
        }
    }
}
