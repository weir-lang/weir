//! Built-in calls: arity and operands, and the blocking built-ins.

use super::arith::{bit_not, bit_op, bits_op, saturating_op};
use super::bytes::int_arg;
use super::slots::Slotted;
use super::*;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// The backing `Alloc` instance of `name[c]()`: one capability, live (design decision 36).
    fn backing_alloc(&mut self, name: Builtin, env: &Env<'_>, caps: &[CapArg]) -> R<Id> {
        if caps.len() != 1 {
            return ill(format!(
                "`{name}` takes 1 backing capability, given {}",
                caps.len()
            ));
        }
        let i = self.cap_arg(env, &caps[0])?;
        if self.insts[i].role != Role::Alloc {
            return ill(format!("`{name}` takes an `Alloc` capability"));
        }
        self.alloc_live(i, &format!("`{name}`"))?;
        Ok(i)
    }

    /// Built-in `name`, of attributes `spec`, called at `e`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn builtin(
        &mut self,
        name: Builtin,
        spec: &crate::syntax::Spec,
        targs: &'p [(Ty, Span)],
        caps: &'p [CapArg],
        args: &'p [Expr],
        env: Env<'p>,
        e: &'p Expr,
    ) -> R<Mode<'p>> {
        self.effects += 1;
        match spec.targs {
            TypeArity::AtMostOne if targs.len() > 1 => {
                return ill(format!(
                    "`{name}` takes at most 1 type argument, given {}",
                    targs.len()
                ));
            }
            TypeArity::Exact(k) if targs.len() != k => {
                return ill(format!(
                    "`{name}` takes {k} type argument(s), given {}",
                    targs.len()
                ));
            }
            _ => {}
        }
        // The operands evaluated before `builtin_done`; it reads the others as places or names.
        let ops = &args[spec.lead..args.len() - spec.trail];
        let ids = match spec.caps {
            CapArity::None | CapArity::Sys => Ids::NONE,
            CapArity::Panic | CapArity::Any | CapArity::Device | CapArity::Loopback => {
                self.cap_args(&env, caps)?
            }
            CapArity::Alloc => Ids::one(self.backing_alloc(name, &env, caps)?),
        };
        if ops.is_empty() {
            self.point = Some(e);
            let none = Vals::with_capacity(0);
            return self.builtin_done(name, spec.caps, targs, args, e.span, ids, none, env);
        }
        self.args(
            e,
            Operands::Exprs(ops),
            env,
            Then::Builtin {
                name,
                arity: spec.caps,
                targs,
                args,
                caps: ids,
            },
        )
    }

    /// Built-in `name`, whose capabilities are as `arity` says, called at `at` with its operands
    /// evaluated (`vals`): those that only read them read them in place, those that keep or grow
    /// them take them as a vector.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn builtin_done(
        &mut self,
        name: Builtin,
        arity: CapArity,
        targs: &'p [(Ty, Span)],
        args: &'p [Expr],
        at: Span,
        caps: Ids,
        mut vals: Vals<'p>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        // A built-in's access goes through the reference its walk of an operand ends in; one
        // through a raw pointer has no tracked provenance (`alias.rs`).
        self.via.set(alias::UNKNOWN);
        match arity {
            CapArity::Device | CapArity::Loopback => {
                for &i in caps.iter() {
                    self.row_inst(i, name)?;
                }
            }
            CapArity::Sys => self.row_root(RootEffect::Sys, name)?,
            _ => {}
        }
        if vals.iter().any(|v| matches!(v, Value::Simd(..))) && simd::lanewise(name) {
            return self.simd_lanewise(name, caps.to_vec(), vals.into_vec(), env);
        }
        match name {
            Builtin::Simd(op) => self.simd_op(op, targs, caps.to_vec(), vals.into_vec(), env),
            Builtin::Array(op) => self.array_op(op, targs, caps.to_vec(), vals.into_vec(), env),
            Builtin::Raw(op) => self.raw_op(op, targs, at, caps.to_vec(), vals.into_vec(), env),
            Builtin::Rc(count) => {
                let payload = vals.pop().expect("arg");
                let i = caps[0];
                let region = self.inst_region(i)?;
                // The cell is its header (`WeirRcHdr`, 16 bytes), padded in front to the
                // payload's alignment, and the payload (native `rc_payload_offset`).
                let (size, align) = self.value_layout(&payload);
                let at = Placing {
                    layout: (align.max(16) + size, align.max(8)),
                    owner: matches!(self.insts[i].kind, InstKind::Region(_)),
                };
                self.k.push(K::RcAlloced {
                    count,
                    region,
                    payload: Box::new(payload),
                    env: env.clone(),
                    at,
                });
                let l = self.layout_value(at.layout)?;
                self.perform(i, "alloc", vec![l], env)
            }
            // A clone is a relaxed increment (native `fetch_add`): no happens-before edge.
            Builtin::RcClone(_) => {
                let Some(Value::Ref(p, _)) = vals.pop() else {
                    return ill("`rc_clone` takes a reference to an `Rc`");
                };
                let Value::Rc(o) = self.peek(&p)? else {
                    return ill("`rc_clone` takes a reference to an `Rc`");
                };
                self.check_obj(o)?;
                self.objs[o].add_handle();
                Ok(Mode::Ret(Value::Rc(o)))
            }
            Builtin::Task | Builtin::TaskIn => {
                let Some(Value::Closure(f)) = vals.pop() else {
                    return ill("`task` takes a closure");
                };
                let Some(Bind::SelfInst(inst)) = lookup(&env, "self") else {
                    return ill("`task` outside a clause");
                };
                // `task_in(g, f)`'s task counts in `g` from here (R-Device clause 15).
                let group = match vals.pop() {
                    Some(g) => Some(self.group_enter(inst, g)?),
                    None => None,
                };
                // The task's frame comes from the backing allocator of the handler's table.
                if let Some(t) = self.table_of(inst) {
                    let a = self.tables[t].backing;
                    self.alloc_live(a, "a task's frame")?;
                    // R-ShareCap: an exclusive-receiver token is affine.
                    if let Some(c) = self.insts[a].thread
                        && c != self.thread
                    {
                        return viol(
                            Monitor::Migration,
                            format!(
                                "a task's frame allocated on thread {} through an exclusive `Alloc` handler created on thread {c}",
                                self.thread
                            ),
                        );
                    }
                }
                // The task's frame is a chunk of the table's backing (R-FrameAlloc clause 1): its
                // `alloc` runs, charged as any perform on it (R-BoundSupply clause 2).
                match self.table_of(inst) {
                    Some(t) => {
                        let a = self.tables[t].backing;
                        let what = "a task's frame";
                        self.frame_take(a, what, Framed::Task { inst, f, group })
                    }
                    None => self.task_made(inst, f, group, None),
                }
            }
            Builtin::Atomic(op) => self.atomic_op(op, targs, vals.into_vec(), &env),
            Builtin::Fence | Builtin::CompilerFence => self.fence_op(name, vals.into_vec()),
            Builtin::Mutex => {
                let v = vals.pop().expect("arg");
                let v = match targs.first().map(|(t, _)| subst_ty_env(t, &env)).as_deref() {
                    Some(&Ty::Fixed(it)) => Self::coerce_fixed(it, v),
                    _ => v,
                };
                let cell = self.new_cell("<mutex>", v);
                let m = self.mutexes.push(MutexCell::new(cell));
                Ok(Mode::Ret(Value::Mutex(m)))
            }
            Builtin::Slot(op) => {
                let loopback = self.loopback_cap(&caps);
                self.slot_op(op, args, vals.into_vec(), &env, loopback)
            }
            Builtin::SlotSubmit => {
                let Some((op, ops)) = device_operand(&args[3]) else {
                    return ill("`slot_submit` takes a device op as its last operand");
                };
                let at = self.point.expect("a built-in call is being evaluated");
                let loopback = self.loopback_cap(&caps);
                let then = Then::Submit(args, op, vals.into_vec(), loopback);
                self.args(at, Operands::Exprs(ops), env, then)
            }
            Builtin::Push => {
                let q = self.queue_at(&args[0], &env)?;
                self.access(Loc::Queue(q), Acc::Write)?;
                let v = vals.pop().expect("arg");
                step!(
                    self,
                    StepKind::Push {
                        queue: q,
                        cont: match v {
                            Value::Cont(c) => Some(c),
                            _ => None,
                        },
                    }
                );
                self.queues[q].push_back(v);
                Ok(Mode::Ret(Value::Unit))
            }
            Builtin::AllocRef | Builtin::LeakRef => {
                let r = self.owner_at(&env, &args[0])?;
                self.live_region(r, "allocation into a released region")?;
                let v = vals.pop().expect("arg");
                // The value is a bump in the owner's chunks, and a tracked one's destructor-list
                // node another (native `alloc_ref`, rt.c `drop_node_push`), so a backing sees the
                // chunk requests native code makes.
                let layout = self.value_layout(&v);
                let of = RefOf {
                    r,
                    v,
                    op: name,
                    arg: &args[0],
                };
                self.owner_alloc(r, layout, Got::Ref(of))
            }
            Builtin::Replace => self.replace_op(vals.into_vec()),
            Builtin::Swap => self.swap_op(vals.into_vec()),
            Builtin::Unbox => self.unbox(vals.into_vec(), destroy_caps(env, Some(caps.to_vec()))),
            Builtin::Proved(_) => self.proved_arith_op(name, vals),
            Builtin::Add
            | Builtin::Sub
            | Builtin::Mul
            | Builtin::Div
            | Builtin::Rem
            | Builtin::Shl
            | Builtin::Shr => self.panic_arith_op(name, &caps, vals, env),
            Builtin::BitAnd => bit_op(vals, |x, y| x & y),
            Builtin::BitOr => bit_op(vals, |x, y| x | y),
            Builtin::BitXor => bit_op(vals, |x, y| x ^ y),
            Builtin::BitNot => bit_not(vals),
            Builtin::Unwrap | Builtin::Expect => {
                self.panic_unwrap_op(name, targs, caps.to_vec(), vals.into_vec(), env)
            }
            Builtin::PanicBounds => {
                let [i, len] = &vals[..] else {
                    return ill("`panic_bounds` takes an index and a length");
                };
                let (i, len) = (int_arg(i)?, int_arg(len)?);
                self.trigger_bounds(&caps, i, len, env)
            }
            Builtin::PanicDetail => {
                let [Value::Str(m), detail] = &vals[..] else {
                    return ill("`panic_detail` takes a `Str` and a byte view");
                };
                self.trigger_detail(&caps, m, detail, env)
            }
            Builtin::Bytes(op) => self.bytes_op(op, caps.to_vec(), vals.into_vec(), env),
            Builtin::Word(op) => self.word_op(op, targs, caps.to_vec(), vals.into_vec(), env),
            Builtin::CheckedAdd
            | Builtin::CheckedSub
            | Builtin::CheckedMul
            | Builtin::CheckedDiv
            | Builtin::CheckedRem => self.checked_arith_op(name, vals),
            Builtin::SaturatingAdd => saturating_op(vals, i128::saturating_add),
            Builtin::SaturatingSub => saturating_op(vals, i128::saturating_sub),
            Builtin::SaturatingMul => saturating_op(vals, i128::saturating_mul),
            Builtin::Bits(op) => bits_op(op, vals),
            // A hint to the processor; the interpreter's threads are simulated, so it waits on
            // nothing.
            Builtin::SpinLoop => Ok(Mode::Ret(Value::Unit)),
            // A hint to the cache: its operand was evaluated (a reference's borrow checked as
            // any is), and it reads nothing, so no monitor sees an access (decision 9423).
            Builtin::Prefetch | Builtin::PrefetchWrite => Ok(Mode::Ret(Value::Unit)),
            Builtin::SelectUnpredictable => {
                let b = vals.pop().expect("b");
                let a = vals.pop().expect("a");
                match vals.pop() {
                    Some(Value::Bool(c)) => Ok(Mode::Ret(if c { a } else { b })),
                    _ => ill("`select_unpredictable`'s condition is not a `Bool`"),
                }
            }
            Builtin::Convert(op) => self.convert_op(op, targs, vals.into_vec(), &env),
            Builtin::Float(op) => self.float_op(op, targs, vals.into_vec(), &env),
            Builtin::Gen(op) => self.gen_op(op, args, caps.to_vec(), vals.into_vec(), env),
            Builtin::Arena => Ok(self.new_owner(RegionClass::Arena, caps[0])),
            Builtin::TrackedArena => Ok(self.new_owner(RegionClass::Tracked, caps[0])),
            Builtin::Pool => Ok(self.new_owner(RegionClass::Pool, caps[0])),
            Builtin::Queue => {
                let q = self.queues.push(VecDeque::new());
                Ok(Mode::Ret(Value::Queue(q)))
            }
            // The interpreter's realisation of a `strict` resume (R-Migrate clause 3): the next
            // `resume` of the continuation the running clause holds runs it on another thread,
            // while the clause and the frames below its `with` stay. Anywhere else, and in a
            // clause of a handler that is not `strict`, it moves nothing.
            Builtin::Migrate => {
                let held = (self.k.iter().rev())
                    .find_map(|f| match f {
                        K::Clause { inst, captured, .. } => Some(
                            captured.filter(|_| {
                                matches!(&self.insts[*inst].kind, InstKind::User { decl, .. } if decl.attrs.policy == Policy::Strict)
                            }),
                        ),
                        K::Call { .. } => Some(None),
                        _ => None,
                    })
                    .flatten();
                if let Some(c) = held
                    && matches!(self.conts[c].state, ContState::Fresh(_))
                {
                    self.conts[c].moves = true;
                }
                Ok(Mode::Ret(Value::Unit))
            }
            Builtin::Coin => {
                let b = self.pause_draw() || self.choose(Choice::Coin);
                Ok(Mode::Ret(Value::Bool(b)))
            }
            Builtin::Choice => match &vals[..] {
                [Value::Int(n)] => {
                    let i = self.choose_below(*n);
                    Ok(Mode::Ret(Value::Int(i)))
                }
                _ => ill("`choice` takes one `Int`"),
            },
            Builtin::DiskUnsynced | Builtin::DiskSettle | Builtin::DiskLose => {
                if !self.loopback_cap(&caps) {
                    return ill(format!("`{name}` takes the root's `Loopback`"));
                }
                let n = match (name, &vals[..]) {
                    (Builtin::DiskUnsynced, [Value::Int(who)]) => self.disk_unsynced(*who),
                    (Builtin::DiskSettle, [Value::Int(who), Value::Int(how)]) => {
                        self.disk_settle(*who, *how)
                    }
                    (Builtin::DiskLose, [f, Value::Int(how)]) => self.disk_lose(f, *how)?,
                    _ => return ill(format!("`{name}` takes the wrong operands")),
                };
                Ok(Mode::Ret(Value::Int(n)))
            }
            Builtin::Pop => {
                let q = self.queue_at(&args[0], &env)?;
                self.access(Loc::Queue(q), Acc::Write)?;
                let v = self.queues[q].pop_front();
                step!(
                    self,
                    StepKind::Pop {
                        queue: q,
                        cont: match v {
                            Some(Value::Cont(c)) => Some(c),
                            _ => None,
                        },
                    }
                );
                match v {
                    Some(v) => Ok(Mode::Ret(v)),
                    None => Err(Stop::Halt("pop from an empty queue".into())),
                }
            }
            Builtin::DropEmpty => {
                let p = self.place(&args[0], &env)?;
                let Value::Queue(q) = self.read(&p)? else {
                    return ill("`drop_empty` takes a queue");
                };
                if self.queues[q].is_empty() {
                    Ok(Mode::Ret(Value::Unit))
                } else {
                    Err(Stop::Halt("drop_empty on a non-empty queue".into()))
                }
            }
            Builtin::SysRun | Builtin::SysTry | Builtin::SysRunIn => {
                let (call, operand) = match name {
                    Builtin::SysTry => (SysCall::Try, &args[0]),
                    Builtin::SysRunIn => (SysCall::In(&args[0]), &args[1]),
                    _ => (SysCall::Run, &args[0]),
                };
                let Some((op, ops)) = device_operand(operand) else {
                    return ill(format!("`{name}` takes a device op as its last operand"));
                };
                let e = self.cur_expr.expect("a built-in call is being evaluated");
                self.args(e, Operands::Exprs(ops), env, Then::Sys(op, e, call))
            }
            Builtin::Slots => self.table_new(caps[0]),
            Builtin::Device(_) => ill(
                "a device op is written only as slot_submit's, sys_run's, sys_try's or sys_run_in's operand",
            ),
        }
    }

    /// `replace(p, v)`: stores `v` where the borrow `p` names and returns what it held. The old
    /// value passes to the caller, which owns it, so no glue runs here (unlike a write).
    fn replace_op(&mut self, vals: Vec<Value<'p>>) -> R<Mode<'p>> {
        let mut vals = vals.into_iter();
        let (Some(Value::Ref(p, _)), Some(v)) = (vals.next(), vals.next()) else {
            return ill("`replace` takes a `&mut` borrow and a value");
        };
        Ok(Mode::Ret(self.replace_at(&p, v, None)?))
    }

    /// Stores `v` at `p` and answers the old value, read (moved out) first; else, with `taken`,
    /// the slot was read already, when it held these views, and `Unit` is answered.
    fn replace_at(
        &mut self,
        p: &Place<'p>,
        v: Value<'p>,
        taken: Option<Vec<Viewed<'p>>>,
    ) -> R<Value<'p>> {
        let (s, deeper) = self.walk(p)?;
        if let Slot::Whole(o) = s {
            let old = self.replace_whole(o, v)?;
            self.stamp_write(&Place::at(Root::Obj(o)))?;
            return Ok(old);
        }
        let (views, old) = match taken {
            Some(views) => (views, Value::Unit),
            None => (self.viewed_at(s), self.read(p)?),
        };
        self.race(s, Acc::Write)?;
        let via = self.via.get();
        self.stamp_write(deeper.as_ref().unwrap_or(p))?;
        // A copy value was read as a copy: the one overwritten ends, as an assigned-over one.
        if let Some(Value::Obj(o)) = self.store_over(s, v, views) {
            self.end_inline(o);
        }
        // What the slot now holds is read field by field through a borrow (decision 2281).
        self.via.set(via);
        self.held_access(s, Acc::Write)?;
        Ok(old)
    }

    /// `swap(a, b)`: `*b` read (moved out, or copied), stored at `a` as `replace` stores, and
    /// `a`'s old value stored where `b`'s was. Two whole objects (a box's contents) exchange
    /// their contents in place (`exchange_whole`); with one whole, it is the one `replace`
    /// writes, so its old contents come back as an object for the other place. Either way the
    /// monitors' state is what `let t = replace(a, *b); replace(b, t)` leaves: both places
    /// stamped written (frozen-referent), each written through its own operand's route, and
    /// every slot of both told to `noalias` as stored over what it held, so each footprint is
    /// recomputed from the objects now held in place.
    fn swap_op(&mut self, vals: Vec<Value<'p>>) -> R<Mode<'p>> {
        let mut vals = vals.into_iter();
        let (Some(Value::Ref(a, _)), Some(Value::Ref(b, _))) = (vals.next(), vals.next()) else {
            return ill("`swap` takes two `&mut` borrows");
        };
        // Each walk leaves the route its place was reached by (`Na::via`), through which the
        // writes of what it reaches go.
        let whole = |m: &mut Self, p: &Place<'p>| -> R<(Option<Id>, u64)> {
            let w = match m.walk(p)?.0 {
                Slot::Whole(o) => Some(o),
                _ => None,
            };
            Ok((w, m.via.get()))
        };
        let ((wa, via_a), (wb, via_b)) = (whole(self, &a)?, whole(self, &b)?);
        if let (Some(oa), Some(ob)) = (wa, wb) {
            if oa != ob {
                self.whole_access(ob, Acc::Write)?;
                self.via.set(via_a);
                self.exchange_whole(oa, ob)?;
                self.via.set(via_b);
            }
            self.stamp_write(&Place::at(Root::Obj(oa)))?;
            self.stamp_write(&Place::at(Root::Obj(ob)))?;
            return Ok(Mode::Ret(Value::Unit));
        }
        // The whole one, if any, is written by `replace_at`; the other is read first.
        let (to, from) = if wb.is_some() { (&b, &a) } else { (&a, &b) };
        let views = self.viewed_at(self.walk(from)?.0);
        let moved = self.read(from)?;
        let old = self.replace_at(to, moved, None)?;
        self.replace_at(from, old, Some(views))?;
        Ok(Mode::Ret(Value::Unit))
    }

    /// `panic(m)` through `[p]`, or, when `p` is the root's, a halt reading `m: <detail>`: the
    /// detail's first `PANIC_DETAIL_MAX` bytes as trace text, then `…` if it is longer, copied
    /// here since the unwind destroys what the view borrows (`weir_rt_fatal_detail` natively).
    fn trigger_detail(
        &mut self,
        caps: &[Id],
        m: &str,
        detail: &Value<'p>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let root = (caps.first()).is_some_and(|&p| matches!(self.insts[p].kind, InstKind::Root(_)));
        if !root {
            return self.trigger_panic(caps, m, env);
        }
        let (_, src, off, len) = self.span_arg(detail)?;
        let bytes = self.read_span(src, off, len.min(PANIC_DETAIL_MAX))?;
        self.pay_bytes(bytes.len())?;
        let mut msg = format!("{m}: {}", super::bytes::trace_text(&bytes));
        if len > PANIC_DETAIL_MAX {
            msg.push('…');
        }
        self.trigger_panic(caps, &msg, env)
    }

    fn panic_unwrap_op(
        &mut self,
        name: Builtin,
        targs: &'p [(Ty, Span)],
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let exp_it = targs
            .first()
            .and_then(|(t, _)| match *subst_ty_env(t, &env) {
                Ty::Fixed(it) => Some(it),
                _ => None,
            });
        let expect = if name == Builtin::Expect {
            match vals.pop() {
                Some(Value::Str(s)) => Some(s),
                _ => return ill("`expect` message is not a `Str`"),
            }
        } else {
            None
        };
        let Some(Value::Obj(o)) = vals.pop() else {
            return ill(format!("`{name}` takes an `Option`"));
        };
        self.check_obj(o)?;
        let ObjKind::Variant(_, v) = self.objs[o].kind else {
            return ill(format!("`{name}` takes an `Option`"));
        };
        if std::ptr::eq(v, self.prep.some.1) {
            let Some(val) = self.objs[o].fields[0].take() else {
                return viol(Monitor::ObjectLiveness, "a moved-out place is read");
            };
            self.touch(&val)?;
            self.consumed(o);
            let val = match exp_it {
                Some(it) => Self::coerce_fixed(it, val),
                None => val,
            };
            Ok(Mode::Ret(val))
        } else if std::ptr::eq(v, self.prep.none.1) {
            self.consumed(o);
            let msg = expect
                .as_deref()
                .unwrap_or("called `Option::unwrap()` on a `None` value");
            self.trigger_panic(&caps, msg, env)
        } else {
            ill(format!("`{name}` takes an `Option`"))
        }
    }

    /// Built-ins on the continuation table `args[0]` names, once the other operands are `vals`;
    /// `loopback` says the device capability named is the root's `Loopback`. The device's own
    /// complete or query its ops in flight; the rest are the table's (`table_op`).
    pub(super) fn slot_op(
        &mut self,
        op: SlotOp,
        args: &'p [Expr],
        mut vals: Vec<Value<'p>>,
        env: &Env<'p>,
        loopback: bool,
    ) -> R<Mode<'p>> {
        // `slot_drop` moves the table out of its field; the rest use it in place.
        let t = if op == SlotOp::Drop {
            let p = self.place(&args[0], env)?;
            let Value::Slots(t) = self.read(&p)? else {
                return ill("`slot_drop` takes a continuation table");
            };
            t
        } else {
            self.table_at(&args[0], env)?
        };
        if op == SlotOp::Next
            && let Some(j) = self.before_next(t)?
        {
            return self.give_way(j, SimState::SlotNext(t), env.clone());
        }
        if op == SlotOp::Reap
            && let Some(j) = self.before_reap(t)
        {
            return self.give_way(j, SimState::ReapWait(t), env.clone());
        }
        let v = match op {
            SlotOp::New => return self.slot_new(t, false),
            SlotOp::Group => return self.slot_new(t, true),
            SlotOp::Reap => match self.slot_reap(t, loopback)? {
                Some(v) => v,
                None => return self.block_on(SimState::ReapWait(t), env.clone()),
            },
            SlotOp::Enabled => Value::Int(self.enabled_loopback(t).len() as i64),
            SlotOp::BytesAt => {
                let i = match vals.pop() {
                    Some(Value::Int(x)) => x,
                    _ => return ill("`slot_bytes_at` takes an integer operand"),
                };
                let ready = self.enabled_loopback(t);
                match usize::try_from(i).ok().and_then(|i| ready.get(i).copied()) {
                    Some(j) => Value::Int(self.loopback_bytes(t, j)?),
                    None => Value::Int(-1),
                }
            }
            SlotOp::LabelAt => {
                let (Some(Value::Bool(peer)), Some(Value::Int(i))) = (vals.pop(), vals.pop())
                else {
                    return ill("`slot_label_at` takes an integer and a boolean operand");
                };
                let ready = self.enabled_loopback(t);
                match usize::try_from(i).ok().and_then(|i| ready.get(i).copied()) {
                    Some(j) => Value::Int(self.loopback_label(t, j, peer)?),
                    None => Value::Int(-1),
                }
            }
            SlotOp::Timed => Value::Int(self.timed_loopback(t).len() as i64),
            SlotOp::UntilAt => {
                let Some(Value::Int(i)) = vals.pop() else {
                    return ill("`slot_until_at` takes an integer operand");
                };
                match usize::try_from(i).ok().and_then(|i| self.nth_timed(t, i)) {
                    Some(j) => self.loopback_until(t, j),
                    None => Value::Int(i64::MAX),
                }
            }
            SlotOp::ReapAt | SlotOp::FailAt | SlotOp::ShortAt | SlotOp::EndAt => {
                let mut int = || match vals.pop() {
                    Some(Value::Int(x)) => Ok(x),
                    _ => ill(format!("`{}` takes integer operands", op.name())),
                };
                let finish = match op {
                    SlotOp::FailAt => Finish::Fail(int()?),
                    SlotOp::ShortAt => Finish::Short(int()?),
                    SlotOp::EndAt => Finish::End(int()?),
                    _ => Finish::Device,
                };
                let i = int()?;
                let ready = match op {
                    SlotOp::EndAt => self.timed_loopback(t),
                    _ => self.enabled_loopback(t),
                };
                match usize::try_from(i).ok().and_then(|i| ready.get(i).copied()) {
                    Some(j) => {
                        self.complete_inflight(t, j, finish)?;
                        Value::Int(1)
                    }
                    None => Value::Int(0),
                }
            }
            _ => match self.table_op(op, t, vals)? {
                Slotted::Yield(v) => v,
                Slotted::Ret(v) => return Ok(Mode::Ret(v)),
                Slotted::Next => return self.block_on(SimState::SlotNext(t), env.clone()),
            },
        };
        self.yield_point(Mode::Ret(v))
    }

    /// `task(f)` in a clause of instance `inst`, its frame chunk `frame` taken: the task's
    /// continuation, not yet started, of its table's group `group` for `task_in`.
    pub(super) fn task_made(
        &mut self,
        inst: Id,
        f: Shared<Closure<'p>>,
        group: Option<u32>,
        frame: Option<FrameChunk>,
    ) -> R<Mode<'p>> {
        if let Some(h) = &f.held {
            self.moves_tasked(h);
        }
        // A task of a `cross` handler's table has a strand of its own from its spawn, which
        // knows what the spawner did so far, as a release into the table does
        // (`Hb::release_to_task`), and its continuation the strand's start, so that its first
        // run takes the strand up (`Hb::take_up`).
        let (clock, strand) = match self.task_table(inst) {
            Some(t) => {
                let mut clock = Vec::new();
                self.hb.release_to_task(&mut clock, t, None);
                let s = self.task_strand(clock, t)?;
                (self.hb.clock(s), Some(s))
            }
            None => (self.hb.released(), None),
        };
        let c = self.conts.push(Cont {
            state: ContState::Fresh(vec![
                K::WithBody {
                    inst,
                    task: true,
                    frame,
                    group,
                },
                K::TaskStart { f },
            ]),
            inst,
            clock,
            strand,
            taken: None,
            once: false,
            site: None,
            label: 0,
            joined: false,
            moves: false,
            thread: self.thread,
            home: self.thread,
        });
        Ok(Mode::Ret(Value::Cont(c)))
    }

    /// `alloc_ref` or `leak_ref`'s value took its bump: a tracked owner's destructor-list node
    /// is taken next.
    pub(super) fn ref_bumped(&mut self, of: RefOf<'p>) -> R<Mode<'p>> {
        if self.ref_tracked(&of) {
            return self.owner_alloc(of.r, storage::TRACK_NODE, Got::RefNode(of));
        }
        self.ref_placed(of)
    }

    /// Whether `of` is an `alloc_ref` into a tracked owner, whose destructor list holds it.
    fn ref_tracked(&self, of: &RefOf<'p>) -> bool {
        of.op == Builtin::AllocRef && self.regions[of.r].class == Some(RegionClass::Tracked)
    }

    /// `alloc_ref` or `leak_ref`'s storage is taken: the value is placed in its owner.
    pub(super) fn ref_placed(&mut self, of: RefOf<'p>) -> R<Mode<'p>> {
        let track = self.ref_tracked(&of);
        let RefOf { r, v, op, arg } = of;
        // A box is a pointer the region holds, not the region's value (`Ref[r] Box[q] T`).
        let (o, path) = match v {
            Value::Obj(o) if !self.objs[o].boxed => (o, Vec::new()),
            other => (
                self.new_obj(ObjKind::Cell, Vec::new(), vec![Some(other)], None),
                vec![PathStep::Content],
            ),
        };
        self.place_in(o, r, track);
        // `leak_ref` gives the value up as `forget` does (R-Forget): what it owns, a box
        // included, no longer counts as live at its region's release.
        if op == Builtin::LeakRef {
            let label = match &arg.kind {
                ExprKind::Var(x) => x.as_str(),
                _ => "leak_ref",
            };
            self.leak(label, Value::Obj(o))?;
        }
        let a = Access::unstamped(true);
        Ok(Mode::Ret(Value::Ref(
            Rc::new(Place {
                root: Root::Obj(o),
                path,
                via: 0,
            }),
            a,
        )))
    }
}
