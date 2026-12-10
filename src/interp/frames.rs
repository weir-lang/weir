//! What a frame does when control comes back to it (`K`): with a value (`ret`), with an abort
//! or cancel unwinding through it (`unwind`), or with a `break`, `continue` or `return` (`exit`);
//! and the loops, reflected literals and `match`es whose next step a frame takes.

use std::sync::Arc as Rc;

use super::*;

impl<'a, 'p, 't> M<'a, 'p, 't> {
    pub(super) fn ret(&mut self, f: K<'p>, v: Value<'p>) -> R<Mode<'p>> {
        Ok(match f {
            // `ret_top` starts every statement in place: this is the block's end.
            K::Stmts {
                b,
                next,
                mut env,
                mut cells,
                bind: pending,
                scope,
            } => {
                if pending.is_some() {
                    self.identity_let(b, next, &env, &v)?;
                }
                match pending {
                    Some(n) => Self::bind_let(
                        &mut self.cells,
                        (self.prep, self.idx),
                        b,
                        next,
                        &mut env,
                        &mut cells,
                        n,
                        v,
                    ),
                    None => self.dropped(None, "_", v)?,
                }
                match &b.tail {
                    Some(t) => {
                        self.k.push(K::Tail {
                            cells,
                            scope,
                            end: Site::End(b),
                        });
                        Mode::Eval(t, env)
                    }
                    None => self.end_scope(cells, Site::End(b), Value::Unit)?,
                }
            }
            K::Tail { cells, end, .. } => self.end_scope(cells, end, v)?,
            // `ret_top` takes every operand but the last in place.
            K::Args(a) => {
                let ArgFrame {
                    at,
                    mut done,
                    env,
                    then,
                    ..
                } = *a;
                let mut v = v;
                self.hold_arg(&then, done.len(), &mut v)?;
                done.push(v);
                self.then(at, then, done, env)?
            }
            K::BinR { op, rhs, env } => self.bin_rhs(op, v, rhs, env)?,
            K::BinL { op, lhs } => Mode::Ret(self.bin(op, lhs, v)?),
            K::If { t, e, env } => self.branch(v, t, e, env)?,
            K::Event => {
                // A `Str`, or a borrow of bytes as trace text (decision 4509).
                let s: Rc<str> = match v {
                    Value::Str(s) => s,
                    v @ Value::Ref(..) => self.bytes_text(vec![v])?.into(),
                    _ => return ill("`event` takes a `Str` or a borrow of bytes"),
                };
                self.trace_entry(s.to_string());
                Mode::Ret(Value::Unit)
            }
            K::Loop { label, body, env } => {
                self.dropped(Some(Site::value_of(body)), "loop body value", v)?;
                if let Some(o) = self.owing.take() {
                    return self.drain(o, Freed::Ret(K::Loop { label, body, env }, Value::Unit));
                }
                self.iterate(label, body, env)?
            }
            K::ForBounds { e, env, lo: None } => {
                let ExprKind::For { hi, .. } = &e.kind else {
                    unreachable!("a `for` frame")
                };
                self.k.push(K::ForBounds {
                    e,
                    env: env.clone(),
                    lo: Some(v),
                });
                Mode::Eval(hi, env)
            }
            K::ForBounds {
                e,
                env,
                lo: Some(lo),
            } => {
                let ExprKind::For {
                    inclusive,
                    var,
                    body,
                    ..
                } = &e.kind
                else {
                    unreachable!("a `for` frame")
                };
                let state = ForState::new(&lo, &v, *inclusive)?;
                // A `Buf<u8>`'s drop glue, at one unit of fuel (decision 4541).
                if self.scalar_destroy_loop(body, var, &state, &env)? {
                    return Ok(Mode::Ret(Value::Unit));
                }
                self.for_iter(e, state, env)?
            }
            K::ParWidth { e, env } => {
                let ExprKind::Par { cap, var, body, .. } = &e.kind else {
                    unreachable!("a `par` frame")
                };
                let th = self.cap(&env, cap)?;
                self.row_inst(th, "par")?;
                self.row_ground(prelude::PAR_GROUND, "par")?;
                self.par(th, var, v, body, env)?
            }
            K::For {
                e,
                state,
                cell,
                env,
            } => {
                let ExprKind::For { body, .. } = &e.kind else {
                    unreachable!("a `for` frame")
                };
                let at = Some(Site::value_of(body));
                self.dropped(at, "loop body value", v)?;
                if let Some(o) = self.owing.take() {
                    let f = K::For {
                        e,
                        state,
                        cell,
                        env,
                    };
                    return self.drain(o, Freed::Ret(f, Value::Unit));
                }
                self.end_cells(at, &[cell])?;
                self.for_iter(e, state, env)?
            }
            K::FieldLoop {
                var,
                items,
                next,
                body,
                env,
            } => {
                self.dropped(Some(Site::value_of(body)), "loop body value", v)?;
                if let Some(o) = self.owing.take() {
                    let f = K::FieldLoop {
                        var,
                        items,
                        next,
                        body,
                        env,
                    };
                    return self.drain(o, Freed::Ret(f, Value::Unit));
                }
                self.field_iter(var, items, next, body, env)?
            }
            K::ReflectLit {
                field,
                items,
                mut vals,
                value,
                env,
                lit,
            } => {
                vals.push(v);
                self.lit_iter(field, items, vals, value, env, lit)?
            }
            K::Assign { place, env, at } => self.assign(place, &env, at, v)?,
            K::Abort { inst, at } => self.abort(Unwind {
                target: inst,
                payload: Payload::Abort(v),
                sites: Sites::at(Some(at)),
            })?,
            K::Complete { k, v: done } => {
                self.dropped(None, "resumed value", v)?;
                self.resume_cont(k, done)?
            }
            K::Resume { k, env, at } => {
                let c = self.take_cont(&env, k)?;
                self.point = Some(at);
                self.drive_cont(c, Some(v), at)?
            }
            // The clause's blocks have ended with the placeholder `drive_cont` gave them.
            K::TailDrive { cont, v: dv, at } => {
                self.point = Some(at);
                self.resume_cont(cont, dv)?
            }
            K::Call {
                name,
                cells,
                site,
                body,
                pause,
                rare,
                ..
            } => {
                step!(self, StepKind::Return(Frame::Fn(name)));
                self.end_cells(Some(Site::End(body)), &cells)?;
                self.point = site;
                let (frame, ident) = rare.map_or((None, None), |r| (r.frame, r.identity));
                if let Some(f) = frame {
                    self.frame_give(f)?;
                }
                if let Some(t) = ident
                    && let Some(hit) = self.identity_walk(&mut identity::Walk::new(), &v, &t)
                {
                    return self.identity_viol(hit, || format!("the result of `{name}`"));
                }
                if pause {
                    self.pause_point(v, site, After::Call)?
                } else {
                    Mode::Ret(v)
                }
            }
            K::Clause {
                inst,
                op,
                cells,
                excl,
                site,
                captured,
                rare,
            } => {
                let end = self.clause_end(inst, op);
                self.leave_clause((inst, op), &cells, excl, end, StepKind::Return)?;
                if let Some(f) = rare.and_then(|r| r.frame) {
                    self.frame_give(f)?;
                }
                if captured.is_none()
                    && matches!(self.op_kind(inst, op), Some(Kind::Tail | Kind::Fallible))
                {
                    self.identity_op(inst, op, None, &v)?;
                }
                // A captured clause's value is its `with`'s.
                self.point = match captured {
                    Some(_) => self.insts[inst].with,
                    None => site,
                };
                Mode::Ret(v)
            }
            K::Terminal { op } => {
                return viol(
                    Monitor::TerminalReturn,
                    format!("terminal clause `{op}` returned"),
                );
            }
            K::WithBody {
                inst,
                task,
                frame,
                group,
                ..
            } => {
                if task && self.executor(inst) {
                    self.task_ended();
                }
                self.base_ended(inst, group);
                if let Some(f) = frame {
                    self.frame_give(f)?;
                }
                Mode::Ret(v)
            }
            // Start frames exist only while a cancel unwinds a task that never started.
            K::Guard { .. }
            | K::Shield
            | K::Within(_)
            | K::StartGuard { .. }
            | K::StartEnd { .. } => Mode::Ret(v),
            K::WithOuter { inst, thread } => {
                self.set_thread(thread);
                self.exit_with(inst, v)?
            }
            K::Finally { inst, v: result } => {
                step!(
                    self,
                    StepKind::Return(Frame::Finally {
                        inst,
                        handler: self.inst_name(inst),
                    })
                );
                self.dropped(self.finally_end(inst), "finally value", v)?;
                self.finish_with(inst)?;
                Mode::Ret(result)
            }
            K::ResumeRet {
                inst,
                loan,
                cancel,
                back,
                end,
                site,
                thread,
            } => {
                self.point = site;
                self.set_loan(inst, loan);
                self.leave_cont(back, end, thread);
                Mode::Ret(if cancel { Value::Unit } else { v })
            }
            K::Cleanup { pending } => {
                step!(
                    self,
                    StepKind::CleanupDone {
                        payload: pending.name(),
                        target: pending.target,
                    }
                );
                self.dropped(None, "cleanup value", v)?;
                Mode::Unwind(pending)
            }
            K::DropBody { obj, caps, site } => {
                self.point = site;
                step!(
                    self,
                    StepKind::Return(Frame::Drop {
                        obj: self.serial(obj),
                        ty: self.ty(obj),
                    })
                );
                self.dropped(None, "drop glue value", v)?;
                if let Some(o) = self.owing.take() {
                    return self.drain(o, Freed::Fields { obj, caps });
                }
                self.drop_fields(obj, caps)
            }
            K::DestroyList(mut d) => match (d.items.pop_front(), d.end) {
                (None, ListEnd::Nothing) => Mode::Ret(d.then),
                (None, ListEnd::Release(r)) => {
                    self.finish_release(r)?;
                    Mode::Ret(d.then)
                }
                (None, ListEnd::Reclaim(o)) => {
                    let c = d.caps.clone();
                    d.end = ListEnd::Nothing;
                    self.k.push(K::DestroyList(d));
                    self.reclaim(o, &c)?
                }
                (Some(item), end) => {
                    let c = d.caps.clone();
                    self.k.push(K::DestroyList(d));
                    match item {
                        Value::Rc(o) => {
                            let by = match end {
                                ListEnd::Release(_) => RcDrop::Release,
                                ListEnd::Nothing | ListEnd::Reclaim(..) => RcDrop::Handle,
                            };
                            self.destroy_rc(o, c, by)?
                        }
                        x => self.destroy(x, c)?,
                    }
                }
            },
            K::Alloced {
                lit,
                vals,
                region,
                at,
                ..
            } => {
                self.live_region(region, "an allocation into a released region")?;
                let st = self.place_on(&v, at)?;
                let o = self.new_lit_obj(*lit, vals);
                self.objs[o].boxed_on(st);
                self.place_in(o, region, false);
                self.identity_obj(o, || format!("a `{}` allocation", self.ty(o)))?;
                Mode::Ret(Value::Obj(o))
            }
            K::RcAlloced {
                count,
                region,
                payload,
                at,
                ..
            } => {
                self.live_region(region, "an allocation into a released region")?;
                let st = self.place_on(&v, at)?;
                // An `Arc` is portable when its payload is (decision 775): its cell has no
                // creator thread; what the payload holds keeps its own.
                let thread = (count == Count::Plain).then_some(self.thread);
                let o = self.new_obj(ObjKind::Rc(count), Vec::new(), vec![Some(*payload)], thread);
                self.objs[o].add_handle();
                self.objs[o].boxed_on(st);
                let track = self.regions[region].class == Some(RegionClass::Tracked);
                self.place_in(o, region, track);
                Mode::Ret(Value::Rc(o))
            }
            K::RawAlloced {
                region,
                len,
                elem,
                align,
                at,
            } => {
                self.live_region(region, "an allocation into a released region")?;
                let st = self.place_on(&v, at)?;
                let alloc = self.new_raw(region, len)?;
                self.raw[alloc].storage = Some(st);
                self.raw[alloc].elem = elem;
                self.raw[alloc].align = align.max(1);
                Mode::Ret(Value::Ptr {
                    alloc,
                    index: 0,
                    tag: 0,
                    past: false,
                    via: alias::UNKNOWN,
                })
            }
            K::Resized { alloc, len, cell } => {
                let grown = match cell {
                    Some(c) => self.resize_kept(alloc, len, c)?,
                    None => matches!(v, Value::Bool(true)),
                };
                if grown {
                    self.resized(alloc, len)?;
                }
                Mode::Ret(Value::Bool(grown))
            }
            K::Realloced {
                alloc,
                len,
                inst,
                at,
                cell,
                moved,
                env,
            } => match (moved, cell) {
                // The old block's `free` returned: the slots are at the new allocation.
                (Some(new), _) => Mode::Ret(Value::Ptr {
                    alloc: new,
                    index: 0,
                    tag: 0,
                    past: false,
                    via: alias::UNKNOWN,
                }),
                // The `resize` clause returned: grown in place, else moved.
                (None, Some(c)) => {
                    if self.resize_kept(alloc, len, c)? {
                        self.resized(alloc, len)?;
                        let st = self.raw[alloc].storage;
                        let new = self.realloc_moved(alloc, len, st)?;
                        Mode::Ret(Value::Ptr {
                            alloc: new,
                            index: 0,
                            tag: 0,
                            past: false,
                            via: alias::UNKNOWN,
                        })
                    } else {
                        self.realloc_alloc(alloc, len, inst, at, env)?
                    }
                }
                // The `alloc` clause returned the new block.
                (None, None) => {
                    let region = self.raw[alloc].region;
                    self.live_region(region, "an allocation into a released region")?;
                    let st = self.place_on(&v, at)?;
                    self.realloc_free(alloc, len, inst, at, st, env)?
                }
            },
            K::Nested(n) => self.nested_ret(*n, v)?,
            K::ParBranch { group, cells } => {
                self.dropped(None, "par branch value", v)?;
                // Unchecked, the value may be an owner: its frees run before the thread parks.
                if let Some(o) = self.owing.take() {
                    let f = K::ParBranch { group, cells };
                    return self.drain(o, Freed::Ret(f, Value::Unit));
                }
                self.branch_done(group, cells)?
            }
            K::ParJoin { group } => {
                let g = &self.groups[group];
                self.hb.par_end(g.parent_strand, &g.strands);
                Mode::Ret(v)
            }
            K::TaskStart { f } => {
                self.dropped(None, "task start value", v)?;
                if let Some(o) = self.owing.take() {
                    return self.drain(o, Freed::Ret(K::TaskStart { f }, Value::Unit));
                }
                self.call_closure(&f, Ids::NONE, Vals::with_capacity(0), false)?
            }
            K::Project { field, at } => self.project(v, field, at)?,
            K::Trapped { .. } => return ill("a `Panic` op returned"),
            // A paused task's resumption delivers the operation's result, not the unit resumed with.
            K::Pause { v: held } => Mode::Ret(held),
            K::CancelHalt => {
                return Err(Stop::Halt("the executor cancelled the task".into()));
            }
            K::Match { arms, env, at } => self.match_val(v, arms, env, at)?,
            K::ExitVal(ValExit::Return, at) => {
                self.point = Some(at);
                Mode::Exit(Box::new(Exit::Return(v)))
            }
            K::ExitVal(ValExit::Break(label), at) => {
                self.point = Some(at);
                Mode::Exit(Box::new(Exit::Break(label, v)))
            }
            K::ExitResume { pending, at } => {
                self.dropped(None, "exit cleanup value", v)?;
                self.point = at;
                Mode::Exit(pending)
            }
            K::LockRelease { mutex, site } => {
                self.release_mutex(mutex)?;
                let m = self.pause_point(v, site, After::Lock)?;
                self.yield_point(m)?
            }
        })
    }

    /// Binary `op`'s left operand has value `lhs`, a number: its right operand `rhs` goes next,
    /// fused when it is a leaf (`M::fused`) under the `K::BinL` the plain machine pushes for it.
    pub(super) fn bin_rhs(
        &mut self,
        op: BinOp,
        lhs: Value<'p>,
        rhs: &'p Expr,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        number_operand(&lhs)?;
        match self.fused(rhs, &env, 1)? {
            Some(v) => Ok(Mode::Ret(self.bin(op, lhs, v)?)),
            None => {
                self.k.push(K::BinL { op, lhs });
                Ok(Mode::Eval(rhs, env))
            }
        }
    }

    /// Binary `op` on its operands' values.
    pub(super) fn bin(&mut self, op: BinOp, lhs: Value<'p>, rhs: Value<'p>) -> R<Value<'p>> {
        match lhs {
            Value::Simd(..) => self.simd_wrap(op, &lhs, &rhs),
            _ => self.eval_bin(op, lhs, rhs),
        }
    }

    /// An `if` whose condition has value `c`: the branch it picks.
    pub(super) fn branch(
        &mut self,
        c: Value<'p>,
        t: &'p Block,
        e: &'p Block,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let Value::Bool(c) = c else {
            return ill("an `if` condition is not a `Bool`");
        };
        Ok(self.block(if c { t } else { e }, env))
    }

    /// Assignment `at` to `place` of value `v`.
    pub(super) fn assign(
        &mut self,
        place: &'p Expr,
        env: &Env<'p>,
        at: &'p Expr,
        v: Value<'p>,
    ) -> R<Mode<'p>> {
        let mut pending = Some(v);
        if let Some(m) = self.gen_guard(place, env, &mut pending)? {
            return Ok(m);
        }
        let p = self.place(place, env)?;
        let v = pending.expect("the stored value");
        match p.root {
            Root::Cell(c) if p.path.is_empty() => self.write_cell(c, v, at)?,
            _ => self.write(&p, v, at)?,
        }
        Ok(Mode::Ret(Value::Unit))
    }

    /// Ends a block activation at `end`.
    fn end_scope(&mut self, cells: Vec<Id>, end: Site<'p>, v: Value<'p>) -> R<Mode<'p>> {
        self.end_cells(Some(end), &cells)?;
        Ok(Mode::Ret(v))
    }

    /// The next iteration of a `loop`. An empty body evaluates no expressions, so the iteration
    /// itself pays fuel.
    fn iterate(&mut self, label: Option<&'p str>, body: &'p Block, env: Env<'p>) -> R<Mode<'p>> {
        self.tick()?;
        self.k.push(K::Loop {
            label,
            body,
            env: env.clone(),
        });
        Ok(self.block(body, env))
    }

    /// The next iteration of counted `for` `e` from `state`, its binder in a fresh cell; the
    /// loop's value once the counter has passed its bound. Each iteration pays fuel.
    fn for_iter(&mut self, e: &'p Expr, state: ForState, env: Env<'p>) -> R<Mode<'p>> {
        let ExprKind::For { var, body, .. } = &e.kind else {
            unreachable!("a `for` frame")
        };
        let Some((v, next)) = state.step() else {
            return Ok(Mode::Ret(Value::Unit));
        };
        self.tick()?;
        let cell = self.cells.push(Cell {
            name: var,
            val: Some(v),
            live: true,
            stamp: 0,
        });
        let ienv = bind(&env, var, Bind::Cell(cell));
        self.k.push(K::For {
            e,
            state: next,
            cell,
            env,
        });
        Ok(self.block(body, ienv))
    }

    /// What a `comptime for` over `domain` binds, in order (W-FieldLoop).
    pub(super) fn loop_items(&self, domain: &LoopDomain, env: &Env<'p>) -> R<Vec<ReflBind>> {
        let (t, fields) = match domain {
            LoopDomain::Variants(t, _) => (t, false),
            LoopDomain::Fields(t, _) => (t, true),
            LoopDomain::VariantFields(v, _) => {
                let r = refl(env, v)?;
                if r.field.is_some() {
                    return ill(format!("`{v}` is a field, not a variant"));
                }
                let n = r.variant.fields.len();
                return Ok((0..n)
                    .map(|i| ReflBind {
                        of: Rc::clone(&r.of),
                        variant: Rc::clone(&r.variant),
                        field: Some(i),
                    })
                    .collect());
            }
        };
        let t = subst_ty_env(t, env).into_owned();
        let reflected = self.idx.reflect(&t);
        let Some(mut vs) = reflected else {
            return ill(format!("`{t}` is not a struct or enum"));
        };
        let is_struct = matches!(&t, Ty::Named(n, ..) if self.idx.struct_decl(n).is_some());
        let of = Rc::new(t);
        if !fields {
            return Ok(vs
                .into_iter()
                .map(|v| ReflBind {
                    of: Rc::clone(&of),
                    variant: Rc::new(v),
                    field: None,
                })
                .collect());
        }
        let (true, Some(v)) = (is_struct, vs.pop()) else {
            return ill(format!("`fields<{of}>()` of a type that is not a struct"));
        };
        let variant = Rc::new(v);
        Ok((0..variant.fields.len())
            .map(|i| ReflBind {
                of: Rc::clone(&of),
                variant: Rc::clone(&variant),
                field: Some(i),
            })
            .collect())
    }

    /// Iteration `next` of a `comptime for`, in a fresh scope; a field binder also names its
    /// type there. Like `iterate`, each iteration pays fuel.
    pub(super) fn field_iter(
        &mut self,
        var: &'p str,
        items: Vec<ReflBind>,
        next: usize,
        body: &'p Block,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let Some(item) = items.get(next).cloned() else {
            return Ok(Mode::Ret(Value::Unit));
        };
        self.tick()?;
        let ienv = refl_env(var, item, &env);
        self.k.push(K::FieldLoop {
            var,
            items,
            next: next + 1,
            body,
            env,
        });
        Ok(self.block(body, ienv))
    }

    /// What a reflected literal over `domain` builds: a struct of the reflected type, or the
    /// variant the binder `v` of `[v] { … }` stands for (a struct's one variant is the struct).
    pub(super) fn reflect_lit(&self, domain: &LoopDomain, env: &Env<'p>) -> R<NewLit<'p>> {
        let (of, name) = match domain {
            LoopDomain::Fields(t, _) | LoopDomain::Variants(t, _) => {
                (subst_ty_env(t, env).into_owned(), None)
            }
            LoopDomain::VariantFields(v, _) => {
                let r = refl(env, v)?;
                if r.field.is_some() {
                    return ill(format!("`{v}` is a field, not a variant"));
                }
                (Ty::clone(&r.of), Some(r.variant.name.clone()))
            }
        };
        let Ty::Named(n, _, targs) = &of else {
            return ill(format!(
                "a literal of `{of}`, which is not a struct or enum"
            ));
        };
        if let Some(s) = self.idx.struct_decl(n) {
            let slots: Rc<[usize]> = (0..s.fields.len()).collect();
            return Ok(NewLit::Struct(s, targs.clone(), slots));
        }
        let (Some(e), Some(name)) = (self.idx.enum_decl(n), name) else {
            return ill(format!("a struct literal of `{of}`, which is not a struct"));
        };
        match e.variants.iter().find(|v| v.name == name) {
            Some(v) => Ok(NewLit::Variant(e, v, targs.clone())),
            None => ill(format!("`{of}` has no variant `{name}`")),
        }
    }

    /// The next field of a reflected literal, once `vals` are evaluated, in a fresh scope with
    /// its binder; the literal's value once every field is. Each field pays fuel, as a field
    /// loop's iteration does.
    pub(super) fn lit_iter(
        &mut self,
        field: &'p str,
        items: Vec<ReflBind>,
        vals: Vec<Value<'p>>,
        value: &'p Block,
        env: Env<'p>,
        lit: Box<NewLit<'p>>,
    ) -> R<Mode<'p>> {
        let Some(item) = items.get(vals.len()).cloned() else {
            return Ok(Mode::Ret(Value::Obj(self.new_lit_obj(*lit, vals))));
        };
        self.tick()?;
        let ienv = refl_env(field, item, &env);
        self.k.push(K::ReflectLit {
            field,
            items,
            vals,
            value,
            env,
            lit,
        });
        Ok(self.block(value, ienv))
    }

    /// The fields a reflected literal evaluated before an abort or exit `at` left it, last
    /// first, for destruction (W-FieldLoop clause 5). A linear one has no destructor: it is
    /// abandoned there, which the frame-exit monitor reports.
    fn lit_prefix(&mut self, at: Option<Site<'p>>, vals: Vec<Value<'p>>) -> R<VecDeque<Value<'p>>> {
        let mut items = VecDeque::with_capacity(vals.len());
        for v in vals.into_iter().rev() {
            if self.unmet_val(&v) == Some(Monitor::Linear) {
                self.dropped(at, "evaluated field", v)?;
            } else {
                items.push_back(v);
            }
        }
        Ok(items)
    }

    /// `comptime match &x { [v](p) => arm }`: `arm` with `v` bound to the variant the place
    /// holds (a struct's one variant) and `p` a borrow of the place itself (W-FieldLoop
    /// clause 6).
    pub(super) fn reflect_match(
        &mut self,
        m: Mutability,
        scrutinee: &'p Expr,
        variant: &'p str,
        binder: Option<&'p str>,
        arm: &'p Expr,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let p = self.place(scrutinee, &env)?;
        let (p, zone) = self.resolve_in(p, Zone::OPEN)?;
        let v = self.peek(&p)?;
        let Value::Obj(o) = v else {
            return ill(format!(
                "`comptime match` on {}, which is not a struct or enum",
                self.show(&v)
            ));
        };
        self.check_obj(o)?;
        let (name, held) = match self.objs[o].kind {
            ObjKind::Struct(s) => (&s.name, &s.name),
            ObjKind::Variant(e, cur) => (&e.name, &cur.name),
            kind => {
                return ill(format!(
                    "`comptime match` on `{}`, which is not a struct or enum",
                    kind.name()
                ));
            }
        };
        let of = Ty::Named(name.as_str().into(), None, self.objs[o].targs.clone());
        let Some(found) =
            (self.idx.reflect(&of)).and_then(|vs| vs.into_iter().find(|v| v.name == *held))
        else {
            return ill(format!("`{of}` has no variant `{held}`"));
        };
        let item = ReflBind {
            of: Rc::new(of),
            variant: Rc::new(found),
            field: None,
        };
        let aenv = push(&env, Entry::Refl(variant, item));
        let Some(b) = binder else {
            return Ok(Mode::Eval(arm, aenv));
        };
        let access = self.access_in(&p, m.is_mut(), zone);
        let c = self.new_cell(b, Value::Ref(Rc::new(p), access));
        self.scopes += 1;
        self.k.push(K::Tail {
            cells: vec![c],
            scope: self.scopes,
            end: Site::ArmEnd(arm),
        });
        Ok(Mode::Eval(arm, bind(&aenv, b, Bind::Cell(c))))
    }

    pub(super) fn unwind(&mut self, f: K<'p>, u: Box<Unwind<'p>>) -> R<Mode<'p>> {
        let Some(f) = self.leave_plain(f, u.sites.point())? else {
            return Ok(Mode::Unwind(u));
        };
        Ok(match f {
            K::Stmts { cells, .. } | K::Tail { cells, .. } => {
                self.end_cells(u.sites.point(), &cells)?;
                Mode::Unwind(u)
            }
            K::Call {
                name,
                cells,
                foreign,
                rare,
                ..
            } => {
                step!(self, StepKind::Unwound(Frame::Fn(name)));
                self.end_cells(u.sites.point(), &cells)?;
                if let Some(f) = rare.and_then(|r| r.frame) {
                    self.frame_give(f)?;
                }
                if foreign == Some(Abi::C) {
                    return viol(
                        Monitor::ForeignUnwind,
                        format!(
                            "abort `{}` crossed the frame of extern \"C\" `{name}`",
                            u.name()
                        ),
                    );
                }
                Mode::Unwind(u)
            }
            K::Clause {
                inst,
                op,
                cells,
                excl,
                rare,
                ..
            } => {
                self.leave_clause((inst, op), &cells, excl, u.sites.point(), StepKind::Unwound)?;
                if let Some(f) = rare.and_then(|r| r.frame) {
                    self.frame_give(f)?;
                }
                Mode::Unwind(u)
            }
            K::Terminal { op } => {
                return viol(
                    Monitor::TerminalReturn,
                    format!("terminal clause `{op}` propagated abort `{}`", u.name()),
                );
            }
            K::WithBody {
                inst, frame, group, ..
            } if u.target == inst && !matches!(u.payload, Payload::Exit(_)) => {
                step!(
                    self,
                    StepKind::Caught {
                        payload: u.name(),
                        target: inst,
                        handler: self.inst_name(inst),
                    }
                );
                self.base_ended(inst, group);
                if let Some(f) = frame {
                    self.frame_give(f)?;
                }
                match u.payload {
                    Payload::Raise(op, args) => {
                        if let Some(o) = self.owing.take() {
                            return self.drain(o, Freed::Raise { inst, op, args });
                        }
                        self.raise_at_with(inst, op, args)?
                    }
                    Payload::Abort(v) => Mode::Ret(v),
                    Payload::Cancel => Mode::Ret(Value::Unit),
                    Payload::Exit(_) => unreachable!("excluded by the arm's guard"),
                }
            }
            // An unwind is a `with` exit: `finally` runs as cleanup, then the pending unwind
            // resumes. Only `Halt` skips finalization.
            K::WithOuter { inst, thread } => {
                // The exit runs on the thread its `with` was entered on.
                self.set_thread(thread);
                match u.payload {
                    Payload::Exit(x) if u.target == inst => {
                        let at = u.sites.expr();
                        self.k.push(K::ExitResume { pending: x, at });
                        self.exit_with(inst, Value::Unit)?
                    }
                    _ => {
                        // An abort crossing the `with` runs its exit for the point it left through.
                        if !matches!(u.payload, Payload::Exit(_)) {
                            let at = u.sites.expr();
                            let with = self.insts[inst].with;
                            let root = matches!(&self.insts[inst].kind,
                                InstKind::User { decl, .. } if decl.foreign.is_some());
                            walk!(
                                self,
                                match (at, with) {
                                    (Some(at), Some(with)) => {
                                        let edge = Edge::Finally {
                                            at: at.id,
                                            with: with.id,
                                        };
                                        Ok((edge, at.span, with.span))
                                    }
                                    // Only the root installs a handler with no `with` (`install_model`).
                                    (_, None) if root =>
                                        Ok((Edge::RootFinally, self.span, self.span)),
                                    _ => Err(Node::Finally),
                                }
                            );
                        }
                        self.k.push(K::Cleanup { pending: u });
                        self.exit_with(inst, Value::Unit)?
                    }
                }
            }
            K::Finally { inst, v } => {
                step!(
                    self,
                    StepKind::Unwound(Frame::Finally {
                        inst,
                        handler: self.inst_name(inst),
                    })
                );
                self.dropped(self.insts[inst].with.map(Site::At), "with value", v)?;
                self.finish_with(inst)?;
                // Only the instance whose `finally` resumed the exiting body lies under it.
                match u.payload {
                    Payload::Exit(x) => Mode::Exit(x),
                    _ => Mode::Unwind(u),
                }
            }
            K::Complete { .. } => {
                return Err(Stop::Halt("cancel of a completed op's continuation".into()));
            }
            K::ResumeRet {
                inst,
                loan,
                back,
                end,
                thread,
                ..
            } => {
                self.set_loan(inst, loan);
                self.leave_cont(back, end, thread);
                Mode::Unwind(u)
            }
            // Only an unchecked run unwinds a clause's block end: the drive never ran.
            K::TailDrive { cont, v, .. } => {
                self.dropped(u.sites.point(), "continuation", Value::Cont(cont))?;
                if let Some(v) = v {
                    self.dropped(u.sites.point(), "`resume` value", v)?;
                }
                Mode::Unwind(u)
            }
            K::Guard { guard, env, x } => {
                let at = u.sites.expr();
                walk!(
                    self,
                    match at {
                        Some(at) => {
                            let edge = Edge::Guard {
                                at: at.id,
                                guard: x.id,
                            };
                            Ok((edge, at.span, x.span))
                        }
                        None => Err(Node::Guard),
                    }
                );
                // The guard runs in its own activation, at the point the abort left it from.
                self.point = at;
                self.k.push(K::Cleanup { pending: u });
                self.run_guard(guard, env)?
            }
            // A task cancelled before it started (R-Held clause 9): the guards of its
            // `move(…)` list run in its environment, first entry first, then its moved
            // captures end, as its body's return would have ended them.
            K::TaskStart { f } => {
                if let Some(h) = &f.held {
                    let cells = self.moves_cancelled(h);
                    if !cells.is_empty() {
                        self.k.push(K::StartEnd { cells });
                        for (_, m) in h.cells.iter().rev() {
                            if let Some(guard) = &m.guard {
                                let env = f.env.clone();
                                self.k.push(K::StartGuard { guard, env });
                            }
                        }
                    }
                }
                Mode::Unwind(u)
            }
            K::StartGuard { guard, env } => {
                self.k.push(K::Cleanup { pending: u });
                self.run_guard(guard, env)?
            }
            K::StartEnd { cells } => {
                self.end_cells(u.sites.point(), &cells)?;
                Mode::Unwind(u)
            }
            K::Cleanup { pending } => {
                return viol(
                    Monitor::CleanupEscape,
                    format!(
                        "abort `{}` escaped an `on_abort` block while `{}` was pending",
                        u.name(),
                        pending.name()
                    ),
                );
            }
            K::DropBody { obj, .. } => {
                step!(
                    self,
                    StepKind::Unwound(Frame::Drop {
                        obj: self.serial(obj),
                        ty: self.ty(obj),
                    })
                );
                return viol(
                    Monitor::CleanupEscape,
                    format!(
                        "abort `{}` escaped the drop glue of `{}`",
                        u.name(),
                        self.ty(obj)
                    ),
                );
            }
            K::DestroyList(_) => {
                return viol(
                    Monitor::CleanupEscape,
                    format!("abort `{}` escaped drop glue", u.name()),
                );
            }
            K::ParBranch { .. } => {
                return Err(Stop::Halt(format!(
                    "abort `{}` escaped a `par` branch",
                    u.name()
                )));
            }
            K::ParJoin { group } => {
                self.hb.rejoin(self.groups[group].parent_strand);
                Mode::Unwind(u)
            }
            // An aborted allocation or generation check destroys its own operand (R-Edge clause
            // 11) at the op, the point the abort left the clause from (`Crossing::Clause`), not at
            // the last point the clause ran; then the unwind goes on.
            K::Alloced { lit, vals, env, .. } => {
                let o = self.new_lit_obj(*lit, vals);
                self.point = u.sites.expr();
                self.k.push(K::Cleanup { pending: u });
                self.destroy(Value::Obj(o), DropCaps::Site(env))?
            }
            K::RcAlloced { payload, env, .. } => {
                self.point = u.sites.expr();
                self.k.push(K::Cleanup { pending: u });
                self.destroy(*payload, DropCaps::Site(env))?
            }
            K::Trapped { val, env } => {
                self.point = u.sites.expr();
                self.k.push(K::Cleanup { pending: u });
                self.destroy(val, DropCaps::Site(env))?
            }
            // W-FieldLoop clause 5: the literal destroys the fields it has evaluated, at the point
            // the abort left it from.
            K::ReflectLit { vals, env, .. } => {
                let items = self.lit_prefix(u.sites.point(), vals)?;
                if items.is_empty() {
                    Mode::Unwind(u)
                } else {
                    self.point = u.sites.expr();
                    self.k.push(K::Cleanup { pending: u });
                    self.k.push(DestroyList::frame(
                        items,
                        DropCaps::Site(env),
                        Value::Unit,
                        ListEnd::Nothing,
                    ));
                    Mode::Ret(Value::Unit)
                }
            }
            K::RawAlloced { .. }
            | K::Resized { .. }
            | K::Realloced { .. }
            | K::FieldLoop { .. } => Mode::Unwind(u),
            K::Nested(_) => {
                return ill("an abort out of an allocator clause a region owner or a frame runs");
            }
            K::For { cell, .. } => {
                self.end_cells(u.sites.point(), &[cell])?;
                Mode::Unwind(u)
            }
            K::CancelHalt => {
                return Err(Stop::Halt("the executor cancelled the task".into()));
            }
            K::WithBody { frame, .. } => {
                if let Some(f) = frame {
                    self.frame_give(f)?;
                }
                Mode::Unwind(u)
            }
            K::BinR { .. }
            | K::BinL { .. }
            | K::If { .. }
            | K::Event
            | K::Shield
            | K::Within(_)
            | K::Loop { .. }
            | K::ForBounds { .. }
            | K::ParWidth { .. }
            | K::Assign { .. }
            | K::Abort { .. }
            | K::Resume { .. }
            | K::Project { .. }
            | K::Match { .. }
            | K::ExitVal(..) => Mode::Unwind(u),
            K::Args { .. } | K::Pause { .. } | K::ExitResume { .. } | K::LockRelease { .. } => {
                unreachable!("`leave_plain` ends these frames")
            }
        })
    }

    /// Exit `x`, at the running point, leaves a block activation, ending at `end`.
    fn exit_scope(&mut self, cells: Vec<Id>, x: Box<Exit<'p>>) -> R<Mode<'p>> {
        self.end_cells(self.point.map(Site::At), &cells)?;
        Ok(Mode::Exit(x))
    }

    pub(super) fn exit(&mut self, f: K<'p>, x: Box<Exit<'p>>) -> R<Mode<'p>> {
        let Some(f) = self.leave_plain(f, self.point.map(Site::At))? else {
            return Ok(Mode::Exit(x));
        };
        Ok(match f {
            K::Stmts { cells, .. } | K::Tail { cells, .. } => self.exit_scope(cells, x)?,
            K::Loop { label, body, env } => match Exit::at_loop(x, label) {
                Ok(Some(v)) => Mode::Ret(v),
                Ok(None) => self.iterate(label, body, env)?,
                Err(x) => Mode::Exit(x),
            },
            K::ForBounds { .. } | K::ParWidth { .. } => Mode::Exit(x),
            K::For {
                e,
                state,
                cell,
                env,
            } => {
                self.end_cells(self.point.map(Site::At), &[cell])?;
                let ExprKind::For { label, .. } = &e.kind else {
                    unreachable!("a `for` frame")
                };
                match Exit::at_loop(x, label.as_deref()) {
                    Ok(Some(v)) => Mode::Ret(v),
                    Ok(None) => self.for_iter(e, state, env)?,
                    Err(x) => Mode::Exit(x),
                }
            }
            K::FieldLoop {
                var,
                items,
                next,
                body,
                env,
            } => match Exit::at_loop(x, None) {
                Ok(Some(v)) => Mode::Ret(v),
                Ok(None) => self.field_iter(var, items, next, body, env)?,
                Err(x) => Mode::Exit(x),
            },
            // No exit targets a reflected literal: one leaving it destroys its evaluated fields.
            K::ReflectLit { vals, env, .. } => {
                let at = self.point;
                let items = self.lit_prefix(at.map(Site::At), vals)?;
                if items.is_empty() {
                    Mode::Exit(x)
                } else {
                    self.k.push(K::ExitResume { pending: x, at });
                    self.k.push(DestroyList::frame(
                        items,
                        DropCaps::Site(env),
                        Value::Unit,
                        ListEnd::Nothing,
                    ));
                    Mode::Ret(Value::Unit)
                }
            }
            K::Call {
                name,
                cells,
                site,
                rare,
                ..
            } => {
                step!(self, StepKind::Return(Frame::Fn(name)));
                self.end_cells(self.point.map(Site::At), &cells)?;
                if let Some(f) = rare.and_then(|r| r.frame) {
                    self.frame_give(f)?;
                }
                self.point = site;
                match *x {
                    Exit::Return(v) => Mode::Ret(v),
                    _ => {
                        return ill(format!(
                            "`{}` crossed a function or closure boundary",
                            x.name()
                        ));
                    }
                }
            }
            K::Clause {
                inst,
                op,
                cells,
                excl,
                rare,
                ..
            } => {
                let at = self.point.map(Site::At);
                self.leave_clause((inst, op), &cells, excl, at, StepKind::Return)?;
                if let Some(f) = rare.and_then(|r| r.frame) {
                    self.frame_give(f)?;
                }
                match *x {
                    Exit::Return(v) => Mode::Ret(v),
                    _ => return ill(format!("`{}` crossed a clause boundary", x.name())),
                }
            }
            K::Terminal { op } => {
                return viol(
                    Monitor::TerminalReturn,
                    format!("terminal clause `{op}` returned"),
                );
            }
            K::Finally { inst, v: result } => {
                step!(
                    self,
                    StepKind::Return(Frame::Finally {
                        inst,
                        handler: self.inst_name(inst),
                    })
                );
                self.finish_with(inst)?;
                match *x {
                    Exit::Return(v) => {
                        self.dropped(self.point.map(Site::At), "finally value", v)?;
                        Mode::Ret(result)
                    }
                    _ => {
                        self.dropped(self.insts[inst].with.map(Site::At), "with value", result)?;
                        return ill(format!("`{}` crossed a `finally` boundary", x.name()));
                    }
                }
            }
            K::DropBody { obj, caps, site } => {
                step!(
                    self,
                    StepKind::Return(Frame::Drop {
                        obj: self.serial(obj),
                        ty: self.ty(obj),
                    })
                );
                // The glue's `return` ends it as its tail does: what the chain runs next (the
                // fields' glue, an owner's release) runs for the `destroy` that reached it.
                self.point = site;
                match *x {
                    Exit::Return(v) => {
                        self.dropped(None, "drop glue value", v)?;
                        if let Some(o) = self.owing.take() {
                            return self.drain(o, Freed::Fields { obj, caps });
                        }
                        self.drop_fields(obj, caps)
                    }
                    _ => {
                        return viol(
                            Monitor::CleanupEscape,
                            format!("`{}` escaped the drop glue of `{}`", x.name(), self.ty(obj)),
                        );
                    }
                }
            }
            K::WithOuter { inst, thread } => {
                self.set_thread(thread);
                let at = self.point;
                self.k.push(K::ExitResume { pending: x, at });
                self.exit_with(inst, Value::Unit)?
            }
            K::Cleanup { pending } => {
                return viol(
                    Monitor::CleanupEscape,
                    format!(
                        "`{}` escaped an `on_abort` block while `{}` was pending",
                        x.name(),
                        pending.name()
                    ),
                );
            }
            K::DestroyList(_) => {
                return viol(
                    Monitor::CleanupEscape,
                    format!("`{}` escaped drop glue", x.name()),
                );
            }
            K::ParBranch { .. } | K::ParJoin { .. } => {
                return ill(format!("`{}` out of a `par` branch", x.name()));
            }
            K::Alloced { vals, .. } => {
                self.drop_all(self.point.map(Site::At), "evaluated field", vals)?;
                Mode::Exit(x)
            }
            K::RcAlloced { payload, .. } => {
                self.dropped(self.point.map(Site::At), "evaluated operand", *payload)?;
                Mode::Exit(x)
            }
            K::Trapped { val, .. } => {
                self.dropped(self.point.map(Site::At), "evaluated operand", val)?;
                Mode::Exit(x)
            }
            K::RawAlloced { .. } | K::Resized { .. } | K::Realloced { .. } => Mode::Exit(x),
            K::Nested(_) => {
                return ill("an exit out of an allocator clause a region owner or a frame runs");
            }
            // The exit left the body `inst`'s clause or `finally` resumed: their code after
            // `resume` does not run, as for an abort through it (R-Edge at `resume`).
            K::ResumeRet {
                inst,
                loan,
                back,
                end,
                site,
                thread,
                ..
            } => {
                self.set_loan(inst, loan);
                self.leave_cont(back, end, thread);
                // The exit left `inst`'s body at its own point, which the code under the clause
                // takes up again (`Crossing::Resumed`).
                Mode::Unwind(Box::new(Unwind {
                    target: inst,
                    payload: Payload::Exit(x),
                    sites: Sites::at(site).with_body(inst, self.point.map(Site::At)),
                }))
            }
            // `return resume k(v)`: the clause's blocks have ended on the way here.
            K::TailDrive { cont, v, at } => match *x {
                Exit::Return(_) => {
                    self.point = Some(at);
                    self.resume_cont(cont, v)?
                }
                _ => return ill(format!("`{}` crossed a clause boundary", x.name())),
            },
            K::CancelHalt => {
                return Err(Stop::Halt("the executor cancelled the task".into()));
            }
            // Guards do NOT run on a structured exit.
            K::Guard { .. }
            | K::WithBody { .. }
            | K::BinR { .. }
            | K::BinL { .. }
            | K::If { .. }
            | K::Event
            | K::Shield
            | K::Within(_)
            | K::Assign { .. }
            | K::Abort { .. }
            | K::Resume { .. }
            | K::Project { .. }
            | K::TaskStart { .. }
            | K::StartGuard { .. }
            | K::StartEnd { .. }
            | K::Match { .. }
            | K::ExitVal(..) => Mode::Exit(x),
            K::Complete { v: done, .. } => {
                if let Some(d) = done {
                    self.dropped(None, "completion", d)?;
                }
                Mode::Exit(x)
            }
            K::Args { .. } | K::Pause { .. } | K::ExitResume { .. } | K::LockRelease { .. } => {
                unreachable!("`leave_plain` ends these frames")
            }
        })
    }

    /// Leaves a clause frame at `at`, reported as `report` says (a return or an unwind through
    /// it): its locals end and an exclusive receiver's loan is returned.
    fn leave_clause(
        &mut self,
        (inst, op): (Id, &'p str),
        cells: &[Id],
        excl: bool,
        at: Option<Site<'p>>,
        report: fn(Frame<'p>) -> StepKind<'p>,
    ) -> R<()> {
        step!(self, report(self.clause_frame(inst, op)));
        self.end_cells(at, cells)?;
        if excl {
            self.unloan(inst);
        }
        Ok(())
    }

    /// Instance `inst`'s `raise` clause for `op` runs on `args` at its delimiter, the `with`'s
    /// point: an unwind its `with` body caught.
    pub(super) fn raise_at_with(
        &mut self,
        inst: Id,
        op: &'p str,
        args: Vec<Value<'p>>,
    ) -> R<Mode<'p>> {
        let &InstKind::User { decl, .. } = &self.insts[inst].kind else {
            panic!("a user handler");
        };
        let cl = decl.clauses.iter().find(|c| c.op == op).expect("clause");
        self.point = self.insts[inst].with;
        self.call_clause(inst, cl, args, None, None)
    }

    /// The end of instance `i`'s clause for `op`, where its locals end when it returns.
    fn clause_end(&self, i: Id, op: &str) -> Option<Site<'p>> {
        match &self.insts.peek(i).kind {
            InstKind::User { decl, .. } => (decl.clauses.iter())
                .find(|c| c.op == op)
                .map(|c| Site::End(&c.body)),
            InstKind::Root(_) | InstKind::Region(_) => None,
        }
    }

    /// The teardown an abort and a structured exit share, at `at`: frames that only drop what
    /// they hold or restore state end here, before the abort or exit goes on. Any other frame is
    /// returned.
    fn leave_plain(&mut self, f: K<'p>, at: Option<Site<'p>>) -> R<Option<K<'p>>> {
        match f {
            K::Args(a) => {
                self.drop_all(at, "evaluated operand", a.done.into_vec())?;
            }
            K::Pause { v, .. } => self.dropped(at, "operation result", v)?,
            K::ExitResume { pending, .. } => {
                if let Some(v) = pending.value() {
                    self.dropped(at, "exit value", v)?;
                }
            }
            K::LockRelease { mutex, .. } => self.release_mutex(mutex)?,
            f => return Ok(Some(f)),
        }
        Ok(None)
    }

    /// The variant `match` scrutinee `o` holds, the arm that takes it and its pattern there.
    fn match_arm(
        &self,
        o: Id,
        arms: &'p [MatchArm],
    ) -> R<(&'p VariantDecl, &'p MatchArm, &'p VariantPat)> {
        self.check_obj(o)?;
        let ObjKind::Variant(_, v) = self.objs[o].kind else {
            return ill(format!("`match` on `{}`, which is not an enum", self.ty(o)));
        };
        let vname = &v.name;
        let found = arms.iter().find_map(|a| {
            let p = a.pats.iter().find(|p| p.variant == *vname)?;
            Some((a, p))
        });
        let Some((arm, pat)) = found else {
            return ill(format!("`match` has no arm for variant `{vname}`"));
        };
        if pat.binders.len() != self.objs[o].fields.len() {
            return ill(format!(
                "variant `{vname}` has {} payload(s), pattern binds {}",
                self.objs[o].fields.len(),
                pat.binders.len()
            ));
        }
        Ok((v, arm, pat))
    }

    /// The `match` `at`.
    pub(super) fn eval_match(
        &mut self,
        at: &'p Expr,
        mode: MatchMode,
        scrutinee: &'p Expr,
        arms: &'p [MatchArm],
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let MatchMode::Borrow(m) = mode else {
            self.k.push(K::Match {
                arms,
                env: env.clone(),
                at,
            });
            return Ok(Mode::Eval(scrutinee, env));
        };
        let p = self.place(scrutinee, &env)?;
        let (p, zone) = self.resolve_in(p, Zone::OPEN)?;
        let v = self.peek(&p)?;
        let Value::Obj(o) = v else {
            return ill(format!(
                "`match` on {}, which is not an enum",
                self.show(&v)
            ));
        };
        let (variant, arm, pat) = self.match_arm(o, arms)?;
        let access = self.access_in(&p, m.is_mut(), zone);
        let mut aenv = env;
        let mut cells = Vec::new();
        for (i, (b, _)) in pat.binders.iter().enumerate() {
            if b == "_" {
                continue;
            }
            let sub = self.resolve(p.clone().with(PathStep::Payload(variant, i)))?;
            let c = self.new_cell(b, Value::Ref(Rc::new(sub), access));
            cells.push(c);
            aenv = bind(&aenv, b, Bind::Cell(c));
        }
        self.scopes += 1;
        self.k.push(K::Tail {
            cells,
            scope: self.scopes,
            end: Site::ArmEnd(&arm.body),
        });
        Ok(Mode::Eval(&arm.body, aenv))
    }

    /// `match &x { [v](p) => then, _ => otherwise }`: `then` when the place holds variant `v`
    /// (always, for a struct), with `p` a borrow of the place itself (W-FieldLoop).
    pub(super) fn variant_match(
        &mut self,
        m: Mutability,
        scrutinee: &'p Expr,
        variant: &str,
        binder: Option<&'p str>,
        (then, otherwise): (&'p Expr, &'p Expr),
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let want = refl(&env, variant)?;
        if want.field.is_some() {
            return ill(format!("`{variant}` is a field, not a variant"));
        }
        let p = self.place(scrutinee, &env)?;
        let (p, zone) = self.resolve_in(p, Zone::OPEN)?;
        let v = self.peek(&p)?;
        let Value::Obj(o) = v else {
            return ill(format!(
                "`match` on {}, which is not a struct or enum",
                self.show(&v)
            ));
        };
        self.check_obj(o)?;
        let held = match self.objs[o].kind {
            ObjKind::Struct(_) => true,
            ObjKind::Variant(_, cur) => cur.name == want.variant.name,
            kind => {
                return ill(format!(
                    "`match` on `{}`, which is not a struct or enum",
                    kind.name()
                ));
            }
        };
        if !held {
            return Ok(Mode::Eval(otherwise, env));
        }
        let Some(b) = binder else {
            return Ok(Mode::Eval(then, env));
        };
        let access = self.access_in(&p, m.is_mut(), zone);
        let c = self.new_cell(b, Value::Ref(Rc::new(p), access));
        self.scopes += 1;
        self.k.push(K::Tail {
            cells: vec![c],
            scope: self.scopes,
            end: Site::ArmEnd(then),
        });
        Ok(Mode::Eval(then, bind(&env, b, Bind::Cell(c))))
    }

    /// The by-value `match` `at` takes an arm for `v`; payloads its pattern binds to `_` are
    /// dropped there.
    fn match_val(
        &mut self,
        v: Value<'p>,
        arms: &'p [MatchArm],
        env: Env<'p>,
        at: &'p Expr,
    ) -> R<Mode<'p>> {
        let Value::Obj(o) = v else {
            return ill(format!(
                "`match` on {}, which is not an enum or a struct",
                self.show(&v)
            ));
        };
        self.check_obj(o)?;
        let (arm, pat) = match self.objs[o].kind {
            ObjKind::Struct(s) => self.take_apart(o, s, arms)?,
            _ => {
                let (_, arm, pat) = self.match_arm(o, arms)?;
                (arm, pat)
            }
        };
        let mut aenv = env;
        let mut cells = Vec::new();
        let mut dropped = Vec::new();
        for (i, (b, _)) in pat.binders.iter().enumerate() {
            let Some(val) = self.objs[o].fields[i].take() else {
                return viol(Monitor::ObjectLiveness, "a moved-out place is read");
            };
            if b == "_" {
                dropped.push(val);
            } else {
                self.touch(&val)?;
                let c = self.new_cell(b, val);
                cells.push(c);
                aenv = bind(&aenv, b, Bind::Cell(c));
            }
        }
        for d in dropped {
            self.dropped(Some(Site::At(at)), "_", d)?;
        }
        if let Some(owing) = self.owing.take() {
            let then = Freed::Arm {
                o,
                arm,
                cells,
                env: aenv,
            };
            return self.drain(owing, then);
        }
        Ok(self.arm_entered(o, arm, cells, aenv))
    }

    /// The `match` that took object `o` apart enters `arm` with its binders `cells` in `env`.
    pub(super) fn arm_entered(
        &mut self,
        o: Id,
        arm: &'p MatchArm,
        cells: Vec<Id>,
        env: Env<'p>,
    ) -> Mode<'p> {
        self.consumed(o);
        self.scopes += 1;
        self.k.push(K::Tail {
            cells,
            scope: self.scopes,
            end: Site::ArmEnd(&arm.body),
        });
        Mode::Eval(&arm.body, env)
    }

    /// The arm and pattern of the `match` taking struct object `o` of `s` apart (W-Match
    /// clause 3): its one arm, whose one pattern names `s` and binds each field.
    fn take_apart(
        &self,
        o: Id,
        s: &'p StructDecl,
        arms: &'p [MatchArm],
    ) -> R<(&'p MatchArm, &'p VariantPat)> {
        if s.drop.is_some() {
            return ill(format!(
                "`match` takes apart `{}`, whose drop glue must run",
                s.name
            ));
        }
        let one = || {
            ill(format!(
                "`match` taking `{}` apart has one arm with one pattern",
                s.name
            ))
        };
        let [arm] = arms else { return one() };
        let [pat] = &arm.pats[..] else { return one() };
        if pat.variant != s.name {
            return ill(format!(
                "`match` takes `{}` apart with pattern `{}`",
                s.name, pat.variant
            ));
        }
        if pat.binders.len() != self.objs[o].fields.len() {
            return ill(format!(
                "struct `{}` has {} field(s), pattern binds {}",
                s.name,
                self.objs[o].fields.len(),
                pat.binders.len()
            ));
        }
        Ok((arm, pat))
    }
}

/// A binary operator's left operand is a number, else the program is ill-formed.
pub(super) fn number_operand(v: &Value<'_>) -> R<()> {
    match v {
        Value::Int(_) | Value::Fixed(..) | Value::Float(..) | Value::Char(_) | Value::Simd(..) => {
            Ok(())
        }
        _ => ill("an arithmetic or comparison operand is not a number"),
    }
}
