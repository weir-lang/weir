//! Raw allocations (`alloc_raw`) and the raw-pointer built-ins under the `raw` monitor.
//!
//! An inline array's view (`array_view`, R-Array) is a raw allocation too, one per array
//! object (`M::array_view_alloc`): its `elems` names the array, and its slots are the array's
//! elements, its fields, not slots of its own (`slot_val`, `set_slot`). So `slice_ptr` of the
//! view, `ptr_offset`, `ptr_read`, `ptr_ref` and the rest reach the elements through the one
//! `Ptr` provenance, the `raw` monitor checks their range against the array's length and its
//! liveness against the array's storage (`raw_live`), and the race monitor tracks such a slot
//! as the element's field (`raw_loc`), the location safe code reaches.

use super::*;

/// A `Ptr` operand, any: its allocation (`NO_ALLOC` for none), slot and mark bits.
fn ptr_parts(v: Option<Value<'_>>, op: &str) -> R<(usize, usize, usize)> {
    match v {
        Some(Value::Ptr {
            alloc, index, tag, ..
        }) => Ok((alloc, index, tag)),
        _ => ill(format!("`{op}` takes a raw pointer")),
    }
}

/// Whether `v` is a pointer read past a handle (`Value::Ptr::past`).
fn ptr_past(v: Option<&Value<'_>>) -> bool {
    matches!(v, Some(Value::Ptr { past: true, .. }))
}

/// The `noalias` tag of the view pointer `v` was taken from (`Value::Ptr::via`), with `mark`
/// (`M::own_raw`, or 0 where the op only copies the pointer) set beside it.
fn ptr_via(v: Option<&Value<'_>>, mark: u64) -> u64 {
    match v {
        Some(&Value::Ptr { via, .. }) => via | mark,
        _ => super::alias::UNKNOWN,
    }
}

/// A `Ptr` operand of an op that uses its address: its allocation and slot. A pointer with
/// mark bits set, or with no provenance, is a `raw` violation (R-Provenance clauses 2, 3).
fn raw_ptr(v: Option<Value<'_>>, op: &str) -> R<(usize, usize)> {
    let (alloc, index, tag) = ptr_parts(v, op)?;
    if alloc == NO_ALLOC {
        return viol(
            Monitor::Raw,
            format!("`{op}` of a pointer with no provenance (`ptr_null`)"),
        );
    }
    if alloc == FOREIGN_ALLOC {
        return viol(
            Monitor::Raw,
            format!(
                "`{op}` of a foreign pointer: the interpreter holds no memory C owns, so a model hands such a pointer out and takes it back but never reaches through it"
            ),
        );
    }
    if tag != 0 {
        return viol(
            Monitor::Raw,
            format!("`{op}` of a pointer with mark bits {tag} set: untag it with `ptr_tag(p, 0)`"),
        );
    }
    Ok((alloc, index))
}

/// The most slots one raw allocation may have, whatever their size: as many value slots as the
/// memory limit holds. A request for more ends the run where the root or an owner is asked, and
/// where a handler granted it: one that refuses it has its answer (`Quota`).
pub(super) const MAX_RAW_SLOTS: usize = MAX_MEMORY / SLOT_BYTES;

/// A `usize` operand: a count, offset or length.
fn raw_index(v: Option<Value<'_>>, op: &str) -> R<usize> {
    let n = match v {
        Some(Value::Fixed(_, n)) => n,
        Some(Value::Int(n)) => i128::from(n),
        _ => return ill(format!("`{op}` takes a `usize` operand")),
    };
    match usize::try_from(n) {
        Ok(n) => Ok(n),
        Err(_) => ill(format!("`{op}` takes a `usize` operand")),
    }
}

/// The alignment operand an `arity`-operand call of `op` was given, popped off `vals`, else 1
/// (W-Align clause 5: the checker admits only a power of two up to `Align::MAX`).
fn raw_align(vals: &mut Vec<Value<'_>>, arity: usize, op: &str) -> R<usize> {
    if vals.len() < arity {
        return Ok(1);
    }
    let a = raw_index(vals.pop(), op)?;
    if !a.is_power_of_two() {
        return ill(format!("`{op}`'s alignment {a} is no power of two"));
    }
    Ok(a)
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// `op` takes an allocation `alloc_raw` made, which an array's view is not.
    fn not_view(&self, a: usize, op: &str) -> R<()> {
        if self.raw[a].elems.is_some() {
            return viol(
                Monitor::Raw,
                format!("`{op}` of an array's elements, which `alloc_raw` did not allocate"),
            );
        }
        Ok(())
    }

    /// The address slot `k` of raw allocation `a` stands for, counted from a 16-aligned base:
    /// a block's byte, a typed allocation's element on its storage, a byte array's byte from
    /// where it is held (`bytes_base_at`, as `bytes_align_offset` answers), or another array's
    /// element from a base aligned to the element's alignment and no more (storage.rs's address
    /// model).
    pub(super) fn ptr_addr(&self, a: Id, k: usize) -> usize {
        let raw = &self.raw[a];
        match (raw.storage, raw.elems) {
            (Some(l), _) => self.block_addr(l.block) + l.off + k * raw.elem,
            (None, Some(o)) if matches!(self.objs[o].kind, ObjKind::Array(_, _, Store::Bytes)) => {
                self.bytes_base_at(o) + k
            }
            (None, Some(_)) => raw.align + k * raw.elem,
            (None, None) => self.block_addr(a) + k,
        }
    }

    /// The number `ptr_addr` answers for slot `k` of `a`: `ptr_addr`'s model, which says what
    /// alignment does, past a part of the address space each block has to itself.
    fn numbered(&self, a: Id, k: usize) -> usize {
        match a {
            NO_ALLOC => 0,
            FOREIGN_ALLOC => k,
            _ => {
                let mut b = self.raw[a].storage.map_or(a, |l| l.block);
                while let Some(Over::Lease(l)) = self.raw[b].block.as_ref().map(|k| k.over) {
                    b = l.block
                }
                ((b + 1) << 32).wrapping_add(self.ptr_addr(a, k))
            }
        }
    }

    fn raw_writable(&self, a: Id, op: &str) -> R<()> {
        if self.raw[a].read_only {
            return viol(
                Monitor::Raw,
                format!("`{op}` requires writable storage, not a static byte string or `const`"),
            );
        }
        Ok(())
    }

    /// The checks `ptr_slice` makes: the allocation is live and slots `index .. index + n` are
    /// all its slots. A view needs no slot initialised.
    fn raw_range(&self, a: usize, index: usize, n: usize, op: &str) -> R<()> {
        self.raw_live(a, format_args!("`{op}`"))?;
        let raw = &self.raw[a];
        let end = index.saturating_add(n);
        if end > raw.len {
            return viol(
                Monitor::Raw,
                format!(
                    "`{op}` of slots {index}..{end} of a raw allocation of {} slots",
                    raw.len
                ),
            );
        }
        Ok(())
    }

    /// The raw range `(allocation, index, length)` a borrow of a slice view names, reached
    /// through any references and dereferences (as `walk` follows them), and whether the walk
    /// ended past a handle. The walk is a use of the borrow (frozen-referent: `walk_in`'s view
    /// arm checks the range's slots).
    pub(super) fn slice_arg(&self, v: &Value<'p>) -> R<(usize, usize, usize, bool)> {
        let Value::Ref(p, acc) = v else {
            return ill("`slice_ptr` takes a borrow of a slice");
        };
        let mut zone = self.through(Zone::OPEN, *acc);
        match self.walk_in(p, None, &mut zone)?.0 {
            Slot::RawSlice(a, k, n) => Ok((a, k, n, zone.is_past())),
            _ => ill("`slice_ptr` takes a borrow of a slice"),
        }
    }

    /// A raw allocation of `len` slots of `elem` bytes in `region`, whose bytes count against
    /// `MAX_MEMORY` (the program's memory, not the interpreter's slot for each) and which pay for
    /// their making (`pay_bytes`): past the limit, the run ends before they are made.
    pub(super) fn new_raw(&mut self, region: Id, len: usize, elem: usize) -> R<Id> {
        if len > MAX_RAW_SLOTS {
            return Err(Stop::Limit(Limit::Memory));
        }
        self.pay_bytes(SLOT_BYTES * len)?;
        let charged = elem.saturating_mul(len);
        self.mem += charged;
        self.within_memory()?;
        let alloc = (self.raw).push(RawAlloc::typed(region, len, charged));
        self.raw[alloc].elem = elem;
        self.regions[region].add_raw(alloc);
        Ok(alloc)
    }

    /// The `noalias` mark of a raw-pointer built-in called at `at`: `alias::UNSAFE` when the
    /// user's own file calls it, not std or the prelude, so a hit through the route it makes is
    /// that `unsafe` code's obligation (core.md §8.24).
    fn own_raw(&self, at: Span) -> u64 {
        if self.idx.program().library(at.file) {
            0
        } else {
            super::alias::UNSAFE
        }
    }

    /// Whether instance `i` answers a request for storage by a clause of the program's or std's.
    fn may_refuse(&self, i: Id) -> bool {
        matches!(self.insts[i].kind, InstKind::User { .. })
    }

    /// The raw-pointer built-ins, called at `at`, on their evaluated operands, under the `raw`
    /// monitor.
    pub(super) fn raw_op(
        &mut self,
        op: RawOp,
        targs: &'p [(Ty, Span)],
        at: Span,
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let name = op.name();
        match op {
            // `n` slots of `T` on the storage `alloc` of `n · size(T)` bytes returns, aligned to
            // `T`'s alignment or to the operand when that is larger (W-Align clause 2).
            RawOp::AllocRaw => {
                let at_least = raw_align(&mut vals, 2, name)?;
                let len = raw_index(vals.pop(), name)?;
                if len > MAX_RAW_SLOTS && !self.may_refuse(caps[0]) {
                    return Err(Stop::Limit(Limit::Memory));
                }
                let Some((t, _)) = targs.first() else {
                    return ill("`alloc_raw` takes its element type");
                };
                let (elem, align) = self.ty_layout(&subst_ty_env(t, &env));
                let i = caps[0];
                let region = self.inst_region(i)?;
                let at = Placing {
                    layout: (elem.saturating_mul(len), align.max(at_least)),
                    owner: matches!(self.insts[i].kind, InstKind::Region(_)),
                };
                self.k.push(K::RawAlloced {
                    region,
                    len,
                    elem,
                    align,
                    at,
                });
                let l = self.layout_value(at.layout)?;
                self.perform(i, "alloc", vec![l], env)
            }
            // `resize` on the allocation's storage, from its slots' bytes to `m` slots'.
            RawOp::ResizeRaw => {
                let at_least = raw_align(&mut vals, 4, name)?;
                let m = raw_index(vals.pop(), name)?;
                let n = raw_index(vals.pop(), name)?;
                let (a, k) = raw_ptr(vals.pop(), name)?;
                self.not_view(a, name)?;
                if self.raw[a].freed || k != 0 || self.raw[a].len != n {
                    return viol(
                        Monitor::Raw,
                        format!(
                            "`resize_raw` of {n} slots at slot {k} of a live allocation of {}",
                            self.raw[a].len
                        ),
                    );
                }
                let Some(st) = self.raw[a].storage else {
                    return ill("`resize_raw` of an allocation on no storage");
                };
                self.restated_align(a, st, at_least, name)?;
                let to = m.saturating_mul(self.raw[a].elem);
                let i = caps[0];
                // An owner is handed the old size, which it needs to grow its newest block; a
                // handler's clause is handed the block and the new layout only.
                if let InstKind::Region(r) = self.insts[i].kind {
                    self.k.push(K::Resized {
                        alloc: a,
                        len: m,
                        cell: None,
                    });
                    if self.regions[r].released() {
                        return viol(
                            Monitor::RegionLiveness,
                            "an allocation through a released region",
                        );
                    }
                    let old = n.saturating_mul(self.raw[a].elem);
                    let ok = self.owner_resize(r, (st.block, st.off), old, to)?;
                    return Ok(Mode::Ret(ok));
                }
                let (block, cell) = self.lease_block_mut(st);
                self.k.push(K::Resized {
                    alloc: a,
                    len: m,
                    cell: Some(cell),
                });
                let args = vec![block, self.layout_value((to, st.align))?];
                self.perform(i, "resize", args, env)
            }
            // The allocation moves to storage of `m` slots (decision 1241): an arena grows its
            // newest block in place, a pool keeps a block that holds `m` slots, else an owner
            // allocates a new one; the root runs `alloc` and `free`; a handler its `resize`, read
            // back, else its `alloc` and `free`. The slots move to a new allocation every time,
            // so a pointer to the old one is dead.
            RawOp::ReallocRaw => {
                let at_least = raw_align(&mut vals, 4, name)?;
                let m = raw_index(vals.pop(), name)?;
                let n = raw_index(vals.pop(), name)?;
                let (a, k) = raw_ptr(vals.pop(), name)?;
                self.not_view(a, name)?;
                if self.raw[a].freed || k != 0 || self.raw[a].len != n {
                    return viol(
                        Monitor::Raw,
                        format!(
                            "`realloc_raw` of {n} slots at slot {k} of a live allocation of {}",
                            self.raw[a].len
                        ),
                    );
                }
                if m > MAX_RAW_SLOTS && !self.may_refuse(caps[0]) {
                    return Err(Stop::Limit(Limit::Memory));
                }
                let Some(st) = self.raw[a].storage else {
                    return ill("`realloc_raw` of an allocation on no storage");
                };
                self.restated_align(a, st, at_least, name)?;
                let to = m.saturating_mul(self.raw[a].elem);
                let i = caps[0];
                let owner = match self.insts[i].kind {
                    InstKind::Region(r) => Some(r),
                    _ => None,
                };
                let at = Placing {
                    layout: (to, st.align),
                    owner: owner.is_some(),
                };
                if let Some(r) = owner {
                    if self.regions[r].released() {
                        return viol(
                            Monitor::RegionLiveness,
                            "an allocation through a released region",
                        );
                    }
                    let old = n.saturating_mul(self.raw[a].elem);
                    if matches!(
                        self.owner_resize(r, (st.block, st.off), old, to)?,
                        Value::Bool(true)
                    ) {
                        self.resized(a, m)?;
                        let st = self.raw[a].storage;
                        let new = self.realloc_moved(a, m, st)?;
                        return Ok(Mode::Ret(Value::Ptr {
                            alloc: new,
                            index: 0,
                            tag: 0,
                            past: false,
                            via: super::alias::UNKNOWN,
                        }));
                    }
                    let then = Got::Realloc { a, len: m, at, st };
                    return self.owner_alloc(r, at.layout, then);
                }
                if let InstKind::Root(_) = self.insts[i].kind {
                    return self.realloc_alloc(a, m, i, at, env);
                }
                let (block, cell) = self.lease_block_mut(st);
                self.k.push(K::Realloced {
                    alloc: a,
                    len: m,
                    inst: i,
                    at,
                    cell: Some(cell),
                    moved: None,
                    env: env.clone(),
                });
                let args = vec![block, self.layout_value((to, st.align))?];
                self.perform(i, "resize", args, env)
            }
            // A byte array's range as a block of the allocator whose clause runs: the same block
            // for the same range while it lives where it was (storage.rs's address model). The
            // operand is the array (`&mut b`) or a view of it.
            RawOp::BytesStorage => {
                let Some(Value::Ref(p, a)) = vals.pop() else {
                    return ill("`bytes_storage` takes a borrow of bytes");
                };
                let (o, off, len) = match self.walk_through(&p, a)? {
                    Slot::RawSlice(v, off, len) => match self.raw[v].elems {
                        Some(o) => (o, off, len),
                        None => return ill("`bytes_storage` takes a byte array"),
                    },
                    s => match self.slot_val(s) {
                        Some(&Value::Obj(o)) => {
                            let (q, _) = self.resolve_in(Place::clone(&p), Zone::OPEN)?;
                            self.set_home(o, q);
                            (o, 0, self.objs[o].arity())
                        }
                        _ => return ill("`bytes_storage` takes a byte array"),
                    },
                };
                let Some(Bind::SelfInst(i)) = lookup(&env, "self") else {
                    return ill("`bytes_storage` outside an allocator's clause");
                };
                let region = self.inst_region(i)?;
                let at = self.bytes_base(o) + off;
                let found = (self.byte_blocks.get(&(o, off, len)).copied()).filter(|&b| {
                    !self.raw[b].freed && self.raw[b].region == region && self.block_addr(b) == at
                });
                let b = match found {
                    Some(b) => b,
                    None => {
                        let b = self.new_block(region, len, Over::Bytes(o, off, at))?;
                        self.byte_blocks.insert((o, off, len), b);
                        b
                    }
                };
                Ok(Mode::Ret(Value::Ptr {
                    alloc: b,
                    index: 0,
                    tag: 0,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            // Mark bits (R-Provenance clause 3): the pointer keeps its allocation and slot, and
            // `t` must fit in the low bits its slots' alignment leaves zero, else `raw`. A
            // foreign pointer (one made from an address, or a null one stepped) has those of
            // its pointee's alignment its address leaves zero, as natively (the pointee the
            // check recorded, `Index::array_elem`; none known, none).
            RawOp::PtrTag => {
                let t = raw_index(vals.pop(), name)?;
                let past = ptr_past(vals.last());
                let via = ptr_via(vals.last(), 0);
                let (alloc, index, _) = ptr_parts(vals.pop(), name)?;
                let align = match alloc {
                    NO_ALLOC => index,
                    FOREIGN_ALLOC => {
                        let pointee = (targs.first().map(|(t, _)| t))
                            .or_else(|| self.point.and_then(|e| self.idx.array_elem(e)));
                        let of_ty = pointee.map_or(1, |t| self.ty_layout(&subst_ty_env(t, &env)).1);
                        let of_addr = 1usize.checked_shl(index.trailing_zeros());
                        of_ty.min(of_addr.unwrap_or(0))
                    }
                    _ => self.raw[alloc].align,
                };
                if t >= align {
                    return viol(
                        Monitor::Raw,
                        format!(
                            "`ptr_tag` of mark bits {t} on a pointer whose pointee is {align}-aligned: only bits below {align} are free"
                        ),
                    );
                }
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag: t,
                    past,
                    via,
                }))
            }
            RawOp::PtrTagOf => {
                let (_, _, tag) = ptr_parts(vals.pop(), name)?;
                Ok(Mode::Ret(Value::Fixed(IntTy::Usize, tag as i128)))
            }
            // No provenance (R-Provenance clause 2): what `T`'s alignment frees is kept where
            // the slot would be, since no slot is.
            RawOp::PtrNull => {
                let Some((t, _)) = targs.first() else {
                    return ill("`ptr_null` takes its pointee type");
                };
                let (_, align) = self.ty_layout(&subst_ty_env(t, &env));
                Ok(Mode::Ret(Value::Ptr {
                    alloc: NO_ALLOC,
                    index: align.max(1),
                    tag: 0,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            // Address 0 is the null pointer, as C's is (R-Provenance clause 2).
            RawOp::PtrFromAddr => {
                let Some((t, _)) = targs.first() else {
                    return ill("`ptr_from_addr` takes its pointee type");
                };
                let addr = raw_index(vals.pop(), name)?;
                let (_, align) = self.ty_layout(&subst_ty_env(t, &env));
                let (alloc, index) = match addr {
                    0 => (NO_ALLOC, align.max(1)),
                    a => (FOREIGN_ALLOC, a),
                };
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag: 0,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            // An address no other object has: `statics.rs` gives C's storage those above it.
            RawOp::FnAddr => {
                let Some(Value::Str(s)) = vals.pop() else {
                    return ill("`fn_addr` takes a symbol");
                };
                let prog = self.idx.program();
                let links = prog.externs.iter().map(|x| x.symbol());
                let exports = prog.fns.iter().map(|f| f.export.as_deref());
                let at = links.chain(exports).position(|x| x == Some(&*s));
                let Some(at) = at else {
                    return ill(format!("`fn_addr` of `{s}`, which no extern links"));
                };
                Ok(Mode::Ret(Value::Ptr {
                    alloc: FOREIGN_ALLOC,
                    index: 1 << 61 | (at << 4),
                    tag: 0,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            RawOp::PtrAddr => {
                let (a, k, tag) = ptr_parts(vals.pop(), name)?;
                let at = self.numbered(a, k) + tag;
                Ok(Mode::Ret(Value::Fixed(IntTy::Usize, at as i128)))
            }
            // A slot holds a value of one type, so a pointer to another has no allocation here,
            // only its address; cast back to the slot's type it is the pointer it was.
            RawOp::PtrCast => {
                let Some((u, _)) = targs.first() else {
                    return ill("`ptr_cast` takes its pointee type");
                };
                let u = subst_ty_env(u, &env).into_owned();
                let from = self.point.and_then(|e| match &e.kind {
                    ExprKind::Call { args, .. } => self.idx.array_elem(args.first()?),
                    _ => None,
                });
                let from = from.map(|t| subst_ty_env(t, &env).into_owned());
                let p = vals.pop();
                let (a, k, tag) = ptr_parts(p.clone(), name)?;
                // Where no check recorded it, only a `static`'s type is known.
                let from = from.or_else(|| self.static_ty(a).cloned());
                let from = from.unwrap_or(Ty::Error);
                let Some(p) = p else {
                    return ill("`ptr_cast` takes a raw pointer");
                };
                let (alloc, index) = match a {
                    NO_ALLOC => (NO_ALLOC, self.ty_layout(&u).1.max(1)),
                    _ if from == u => return Ok(Mode::Ret(p)),
                    FOREIGN_ALLOC => match self.casts.get(&k) {
                        Some((a, k, t)) if *t == u => (*a, *k),
                        _ => (FOREIGN_ALLOC, k),
                    },
                    _ => {
                        let at = self.numbered(a, k);
                        self.casts.insert(at, (a, k, from));
                        (FOREIGN_ALLOC, at)
                    }
                };
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            RawOp::PtrIsNull => {
                let (alloc, _, _) = ptr_parts(vals.pop(), name)?;
                Ok(Mode::Ret(Value::Bool(alloc == NO_ALLOC)))
            }
            RawOp::PtrAlignOffset => {
                let align = raw_index(vals.pop(), name)?.max(1);
                // Safe, so it accesses nothing: a null pointer is address 0, a tag its bits.
                let (a, k, tag) = ptr_parts(vals.pop(), name)?;
                let addr = match a {
                    NO_ALLOC => 0,
                    FOREIGN_ALLOC => k,
                    _ => self.ptr_addr(a, k),
                } + tag;
                let pad = (align - addr % align) % align;
                Ok(Mode::Ret(Value::Fixed(IntTy::Usize, pad as i128)))
            }
            RawOp::LayoutOf | RawOp::LayoutArray => {
                let Some((t, _)) = targs.first() else {
                    return ill(format!("`{name}` takes its element type"));
                };
                let (size, align) = self.ty_layout(&subst_ty_env(t, &env));
                let size = match op {
                    RawOp::LayoutArray => size.saturating_mul(raw_index(vals.pop(), name)?),
                    _ => size,
                };
                Ok(Mode::Ret(self.layout_value((size, align))?))
            }
            // `Index::layout` of the instance's type: native code's layout (`src/layout.rs`).
            RawOp::SizeOf | RawOp::AlignOf => {
                let Some((t, _)) = targs.first() else {
                    return ill(format!("`{name}` takes its type"));
                };
                let (size, align) = self.ty_layout(&subst_ty_env(t, &env));
                let n = if op == RawOp::SizeOf { size } else { align };
                Ok(Mode::Ret(Value::Fixed(IntTy::Usize, n as i128)))
            }
            // The `raw` monitor checks the assertion `char_from_u32_unchecked` makes (R-Char).
            RawOp::CharFromU32Unchecked => match vals.pop() {
                Some(Value::Fixed(IntTy::U32, n)) => {
                    match u32::try_from(n).ok().and_then(char::from_u32) {
                        Some(c) => Ok(Mode::Ret(Value::Char(c))),
                        None => viol(
                            Monitor::Raw,
                            format!(
                                "`char_from_u32_unchecked({n})`: {n:#x} is no Unicode scalar value"
                            ),
                        ),
                    }
                }
                _ => ill(format!("`{name}` takes a `u32`")),
            },
            // The `raw` monitor checks the assertion `layout_new` makes.
            RawOp::LayoutNew => {
                let align = raw_index(vals.pop(), name)?;
                let size = raw_index(vals.pop(), name)?;
                let fits = size
                    .checked_next_multiple_of(align.max(1))
                    .is_some_and(|s| s <= isize::MAX as usize);
                if !align.is_power_of_two() || !fits {
                    return viol(
                        Monitor::Raw,
                        format!(
                            "`layout_new({size}, {align})`: an alignment that is no power of two, or a size past `isize::MAX`"
                        ),
                    );
                }
                Ok(Mode::Ret(self.layout_value((size, align))?))
            }
            // A storage block is its address and its size at run time (decision 668).
            RawOp::MemPtr => {
                let Some(Value::Ref(p, _)) = vals.pop() else {
                    return ill("`mem_ptr` takes a borrow of a block");
                };
                let (alloc, index, _) = mem_block(Some(self.peek(&p)?), name)?;
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag: 0,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            RawOp::MemIntoPtr => {
                let (alloc, index, _) = mem_block(vals.pop(), name)?;
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag: 0,
                    past: false,
                    via: super::alias::UNKNOWN,
                }))
            }
            // The `raw` monitor's check of the assertion: the `size` bytes at the address are
            // storage that exists. Handing the same bytes out twice is caught where both are
            // placed (overlapping leases) or given back (the root's `free`).
            RawOp::MemFromPtr => {
                let size = raw_index(vals.pop(), name)?;
                let (b, index) = raw_ptr(vals.pop(), name)?;
                self.block_live(b, "`mem_from_ptr` of")?;
                let len = self.raw[b].len;
                if index > len || size > len - index {
                    return viol(
                        Monitor::Raw,
                        format!(
                            "`mem_from_ptr` of {size} bytes at byte {index} of a {len}-byte block"
                        ),
                    );
                }
                Ok(Mode::Ret(Value::Mem {
                    alloc: b,
                    index,
                    size,
                }))
            }
            RawOp::PtrOffset => {
                let by = raw_index(vals.pop(), name)?;
                // Safe: it accesses nothing, so it keeps what the pointer has, provenance or
                // none, mark bits and `noalias` tag included (an access checks them, `raw_ptr`).
                let p = vals.pop();
                let past = ptr_past(p.as_ref());
                let via = ptr_via(p.as_ref(), 0);
                let (alloc, index, tag) = ptr_parts(p, name)?;
                // Wrapping, as Rust's `wrapping_add` and native code's `getelementptr` without
                // `inbounds` step (decisions 12691, 15355): an offset of `0 -% d` steps `d`
                // slots back, a step outside the allocation and back is defined, and a step
                // outside it is met by the access that uses it. A pointer with no provenance
                // (null, or made from an address) steps its address by whole slots of `T` (the
                // pointee the check recorded, `Index::array_elem`), so a null pointer stepped
                // is not null and one stepped back to address 0 is; an unchecked run, knowing
                // no `T`, keeps a null pointer and steps an address by bytes.
                let pointee = (targs.first().map(|(t, _)| t))
                    .or_else(|| self.point.and_then(|e| self.idx.array_elem(e)));
                let (alloc, index) = match (alloc, pointee) {
                    (NO_ALLOC | FOREIGN_ALLOC, Some(t)) => {
                        let (size, align) = self.ty_layout(&subst_ty_env(t, &env));
                        let addr = if alloc == NO_ALLOC { 0 } else { index };
                        let stride = size.next_multiple_of(align.max(1));
                        match addr.wrapping_add(by.wrapping_mul(stride)) {
                            0 => (NO_ALLOC, align.max(1)),
                            a => (FOREIGN_ALLOC, a),
                        }
                    }
                    (NO_ALLOC, None) => (alloc, index),
                    _ => (alloc, index.wrapping_add(by)),
                };
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag,
                    past,
                    via,
                }))
            }
            // A view made from a pointer is a borrow made now, of slots no handle owns unless
            // the pointer was read past one (`Value::Ptr::past`): a shared one freezes its slots
            // from now on (frozen-referent, `walk_in`'s view arm).
            RawOp::PtrSlice | RawOp::PtrSliceMut => {
                let n = raw_index(vals.pop(), name)?;
                let p = vals.pop();
                let past = ptr_past(p.as_ref());
                let via = ptr_via(p.as_ref(), self.own_raw(at));
                let (a, k) = raw_ptr(p, name)?;
                self.raw_range(a, k, n, name)?;
                let mut place = Place::at(Root::RawSlice(a, k, n));
                // Based on the view the pointer was taken from, if any (`alias.rs`), and marked
                // as the user's `unsafe` code's when the user's file makes it.
                place.via = via;
                let write = op == RawOp::PtrSliceMut;
                if write && n != 0 {
                    self.raw_writable(a, name)?;
                }
                let acc = self.access_in(&place, write, Zone::past(past));
                Ok(Mode::Ret(Value::Ref(Rc::new(place), acc)))
            }
            // A use of the view: its walk checks its slots (frozen-referent), and the pointer
            // is past a handle where the walk ended past one. It is based on the view.
            RawOp::SlicePtr => {
                let s = vals.pop().expect("a slice operand");
                let (alloc, index, _, past) = self.slice_arg(&s)?;
                let Value::Ref(sp, _) = s else {
                    return ill(format!("`{name}` takes a borrow of a slice"));
                };
                Ok(Mode::Ret(Value::Ptr {
                    alloc,
                    index,
                    tag: 0,
                    past,
                    via: sp.via,
                }))
            }
            // An access through the pointer: through its tag, if it carries one (`alias.rs`).
            RawOp::PtrRead => {
                let p = vals.pop();
                self.via.set(ptr_via(p.as_ref(), self.own_raw(at)));
                let (a, k) = raw_ptr(p, name)?;
                self.raw_access(a, k, RawUse::Op(op))?;
                let acc = self.raw_read_acc(a, k);
                // A copy is a new object: the fields read are the slot's own.
                let held = self.slot_val(Slot::Raw(a, k)).and_then(Value::object);
                let v = self.raw_take(a, k, name)?;
                self.access(self.raw_loc(a, k), acc)?;
                if let Some(o) = held {
                    self.inline_access(o, acc)?;
                }
                Ok(Mode::Ret(v))
            }
            RawOp::PtrRef | RawOp::PtrMut => {
                let p = vals.pop();
                let past = ptr_past(p.as_ref());
                let via = ptr_via(p.as_ref(), self.own_raw(at));
                let (a, k) = raw_ptr(p, name)?;
                self.raw_access(a, k, RawUse::Op(op))?;
                let write = op == RawOp::PtrMut;
                if write {
                    self.raw_writable(a, name)?;
                }
                let mut place = Place::at(Root::Raw(a, k));
                place.via = via;
                let acc = self.access_in(&place, write, Zone::past(past));
                Ok(Mode::Ret(Value::Ref(Rc::new(place), acc)))
            }
            RawOp::PtrWrite => {
                let v = vals.pop().expect("a value to write");
                let p = vals.pop();
                self.via.set(ptr_via(p.as_ref(), self.own_raw(at)));
                let (a, k) = raw_ptr(p, name)?;
                self.raw_access(a, k, RawUse::Op(op))?;
                self.raw_writable(a, name)?;
                self.race(Slot::Raw(a, k), Acc::Write)?;
                self.raw_put(a, k, v, name)?;
                // What it wrote, read through a borrow later, is read field by field.
                self.race(Slot::Raw(a, k), Acc::Write)?;
                Ok(Mode::Ret(Value::Unit))
            }
            // Each slot moved is checked, recorded and moved as a `ptr_read` and a `ptr_write`
            // would be, so it pays a unit of fuel, once its checks pass: a copy of `n` slots is
            // `n` steps' work, and charged as one step a loop of them would be unbounded.
            // `ptr_move` lets the ranges overlap: it moves slot by slot away from the overlap
            // (from the top when `dst` is above `src`; between two allocations either order is
            // one), so each `dst` slot inside the `src` range was moved out of before it is
            // written, and each `src` slot outside the `dst` range ends uninitialised for
            // non-copy `T`, as `ptr_copy` leaves it.
            RawOp::PtrCopy | RawOp::PtrMove => {
                let n = raw_index(vals.pop(), name)?;
                let d = vals.pop();
                let s = vals.pop();
                let own = self.own_raw(at);
                let (dv, sv) = (ptr_via(d.as_ref(), own), ptr_via(s.as_ref(), own));
                let (d, dk) = raw_ptr(d, name)?;
                let (s, sk) = raw_ptr(s, name)?;
                if n != 0 {
                    self.raw_writable(d, name)?;
                }
                for k in 0..n {
                    let (si, di) = (sk.saturating_add(k), dk.saturating_add(k));
                    self.raw_access(s, si, RawUse::Op(op))?;
                    self.raw_access(d, di, RawUse::Op(op))?;
                    let acc = self.raw_read_acc(s, si);
                    self.via.set(sv);
                    self.race(Slot::Raw(s, si), acc)?;
                    self.via.set(dv);
                    self.race(Slot::Raw(d, di), Acc::Write)?;
                    self.pay(1)?;
                }
                let overlap = s == d && sk < dk.saturating_add(n) && dk < sk.saturating_add(n);
                if op == RawOp::PtrCopy && overlap {
                    return viol(Monitor::Raw, "`ptr_copy` between overlapping slot ranges");
                }
                let down = dk > sk;
                for i in 0..n {
                    let k = if down { n - 1 - i } else { i };
                    let v = self.raw_take(s, sk + k, name)?;
                    self.via.set(dv);
                    self.raw_put(d, dk + k, v, name)?;
                    // A copied value is a new object, written here field by field.
                    self.race(Slot::Raw(d, dk + k), Acc::Write)?;
                }
                Ok(Mode::Ret(Value::Unit))
            }
            RawOp::FreeRaw => {
                let n = raw_index(vals.pop(), name)?;
                let (a, k) = raw_ptr(vals.pop(), name)?;
                self.not_view(a, name)?;
                if self.raw[a].freed {
                    return viol(Monitor::Raw, "`free_raw` of an allocation already freed");
                }
                if k != 0 {
                    return viol(
                        Monitor::Raw,
                        format!("`free_raw` of slot {k}, not the base of its allocation"),
                    );
                }
                let len = self.raw[a].len;
                if n != len {
                    return viol(
                        Monitor::Raw,
                        format!("`free_raw` of {n} slots, but its allocation has {len}"),
                    );
                }
                if (self.raw[a].slots.values()).any(|v| self.owes(v).is_some()) {
                    return viol(
                        Monitor::Raw,
                        "`free_raw` while a slot holds an initialised value that must be destroyed",
                    );
                }
                let r = self.raw[a].region;
                let Some(i) = self.free_cap(caps.into_iter(), r) else {
                    return viol(
                        Monitor::Ambient,
                        "`free_raw` needs a `Free` for its region, and none is supplied",
                    );
                };
                let Some(st) = self.raw[a].storage else {
                    return ill("`free_raw` of an allocation on no storage");
                };
                // Freeing writes every slot still initialised, and what it holds in place, so
                // an access the freeing strand does not order after races it (decision 2281);
                // once recording, each pays a unit of fuel, as `ptr_copy`'s slots do.
                if self.hb.recording() {
                    let held: Vec<usize> =
                        self.raw[a].slots.range(..len).map(|(&k, _)| k).collect();
                    for k in held {
                        self.race(Slot::Raw(a, k), Acc::Write)?;
                        self.pay(1)?;
                    }
                }
                self.free_raw(a, Monitor::Raw);
                self.end_lease(st);
                self.perform(i, "free", vec![Self::lease_block(st)], env)
            }
            RawOp::DestroyRaw => {
                let (a, k) = raw_ptr(vals.pop(), name)?;
                self.raw_access(a, k, RawUse::Op(op))?;
                self.raw_writable(a, name)?;
                self.race(Slot::Raw(a, k), Acc::Write)?;
                let Some(v) = self.set_slot(Slot::Raw(a, k), None) else {
                    return viol(Monitor::Raw, "`destroy_raw` of an uninitialised slot");
                };
                self.destroy(v, destroy_caps(env, Some(caps)))
            }
        }
    }

    /// `realloc_raw` of raw allocation `a` to `len` slots runs its allocator's `alloc` for the
    /// new storage, placed `at` (`K::Realloced` takes the block).
    pub(super) fn realloc_alloc(
        &mut self,
        a: Id,
        len: usize,
        inst: Id,
        at: Placing,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        self.k.push(K::Realloced {
            alloc: a,
            len,
            inst,
            at,
            cell: None,
            moved: None,
            env: env.clone(),
        });
        let l = self.layout_value(at.layout)?;
        self.perform(inst, "alloc", vec![l], env)
    }

    /// `resize_raw` or `realloc_raw` (`op`) of raw allocation `a` on storage `st` names the
    /// alignment its block was allocated at, as its slot count names its length: its slots'
    /// alignment raised to the operand `at_least` (1 when written without one). Native code
    /// hands the stated alignment to `resize` and `alloc`, so a block aligned past its slots'
    /// alignment and restated without its operand would move to a block aligned to less.
    fn restated_align(&self, a: Id, st: Lease, at_least: usize, op: &str) -> R<()> {
        let stated = self.raw[a].align.max(at_least);
        if stated != st.align {
            return viol(
                Monitor::Raw,
                format!(
                    "`{op}` at alignment {stated} of a raw allocation aligned to {}",
                    st.align
                ),
            );
        }
        Ok(())
    }

    /// `realloc_raw`'s `alloc` returned storage `st`: the slots of `a` move there, then the
    /// old block goes back through the allocator's `free` (`K::Realloced` delivers the pointer).
    pub(super) fn realloc_free(
        &mut self,
        a: Id,
        len: usize,
        inst: Id,
        at: Placing,
        st: Lease,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let Some(old) = self.raw[a].storage else {
            return ill("`realloc_raw` of an allocation on no storage");
        };
        let new = self.realloc_moved(a, len, Some(st))?;
        self.end_lease(old);
        self.k.push(K::Realloced {
            alloc: a,
            len,
            inst,
            at,
            cell: None,
            moved: Some(new),
            env: env.clone(),
        });
        self.perform(inst, "free", vec![Self::lease_block(old)], env)
    }

    /// `realloc_raw` of raw allocation `a` to `len` slots through a region owner, off lease
    /// `st`: the owner's allocation `v` holds them, placed `at`.
    pub(super) fn realloc_placed(
        &mut self,
        a: Id,
        len: usize,
        at: Placing,
        st: Lease,
        v: &Value<'p>,
    ) -> R<Mode<'p>> {
        let placed = self.place_on(v, at)?;
        let new = self.realloc_moved(a, len, Some(placed))?;
        self.end_lease(st);
        Ok(Mode::Ret(Value::Ptr {
            alloc: new,
            index: 0,
            tag: 0,
            past: false,
            via: super::alias::UNKNOWN,
        }))
    }

    /// Raw allocation `a`'s first `len` slots move to a new allocation of `len` slots on
    /// storage `st` (`realloc_raw`, decision 1241), each recorded and paid for as `ptr_copy`
    /// moves one; `a` is no longer storage, so a pointer to it is dead, as after `free_raw`.
    pub(super) fn realloc_moved(&mut self, a: Id, len: usize, st: Option<Lease>) -> R<Id> {
        let (region, elem) = (self.raw[a].region, self.raw[a].elem);
        let new = self.new_raw(region, len, elem)?;
        let moved: Vec<usize> = self.raw[a].slots.range(..len).map(|(&k, _)| k).collect();
        for k in moved {
            let acc = self.raw_read_acc(a, k);
            self.race(Slot::Raw(a, k), acc)?;
            self.access(Loc::Raw(new, k), Acc::Write)?;
            self.pay(1)?;
        }
        let old = &mut self.raw[a];
        let mut slots = std::mem::take(&mut old.slots);
        slots.split_off(&len);
        old.freed = true;
        old.moved = true;
        let (align, objects) = (old.align, old.objects);
        self.mem -= std::mem::take(&mut old.charged);
        let raw = &mut self.raw[new];
        raw.slots = slots;
        raw.objects = objects;
        raw.storage = st;
        raw.align = align;
        Ok(new)
    }
}

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A counted `for` from `state` whose body is only `destroy_raw(ptr_offset(p, i))`, `i` its
    /// binder and `p` a variable or a field of one, over slots that each hold a scalar: a
    /// `Buf<u8>`'s drop glue. Each slot is destroyed as `destroy_raw` destroys it (checked live,
    /// race-recorded, emptied), and the loop pays one unit of fuel, not one per slot, so freeing
    /// a megabyte buffer does not exhaust a run (decision 4541). `false`, having done nothing,
    /// for any other loop, or when a slot would not be destroyed cleanly: the iterations then
    /// run, and report it.
    pub(super) fn scalar_destroy_loop(
        &mut self,
        body: &'p Block,
        var: &str,
        state: &ForState,
        env: &Env<'p>,
    ) -> R<bool> {
        let call = |e: &'p Expr, op: RawOp| match &e.kind {
            ExprKind::Call { callee, args, .. }
                if Builtin::from_name(callee) == Some(Builtin::Raw(op)) =>
            {
                Some(args)
            }
            _ => None,
        };
        let ([], Some(tail)) = (&body.stmts[..], body.tail.as_deref()) else {
            return Ok(false);
        };
        let Some([offset]) = call(tail, RawOp::DestroyRaw).map(Vec::as_slice) else {
            return Ok(false);
        };
        let Some([p, i]) = call(offset, RawOp::PtrOffset).map(Vec::as_slice) else {
            return Ok(false);
        };
        let simple = match &p.kind {
            ExprKind::Var(_) => true,
            ExprKind::Field(b, _) => matches!(b.kind, ExprKind::Var(_)),
            _ => false,
        };
        if !simple || !matches!(&i.kind, ExprKind::Var(x) if x == var) {
            return Ok(false);
        }
        let ptr = match &p.kind {
            ExprKind::Var(x) => self.read_var(env, x)?,
            _ => {
                let place = self.place(p, env)?;
                self.read(&place)?
            }
        };
        let Value::Ptr {
            alloc: a,
            index: k,
            tag: 0,
            ..
        } = ptr
        else {
            return Ok(false);
        };
        let mut at = Vec::new();
        let mut s = *state;
        while let Some((v, next)) = s.step() {
            let i = match v {
                Value::Fixed(_, n) => n,
                Value::Int(n) => i128::from(n),
                _ => return Ok(false),
            };
            let Some(slot) = usize::try_from(i).ok().and_then(|i| k.checked_add(i)) else {
                return Ok(false);
            };
            let scalar = backed(a)
                && self
                    .raw_access(a, slot, RawUse::Op(RawOp::DestroyRaw))
                    .is_ok()
                && matches!(
                    self.raw[a].slots.get(&slot),
                    Some(
                        Value::Fixed(..)
                            | Value::Int(_)
                            | Value::Bool(_)
                            | Value::Char(_)
                            | Value::Unit
                    )
                );
            if !scalar {
                return Ok(false);
            }
            at.push(slot);
            s = next;
        }
        self.tick()?;
        for slot in at {
            self.race(Slot::Raw(a, slot), Acc::Write)?;
            self.set_slot(Slot::Raw(a, slot), None);
        }
        Ok(true)
    }
}
