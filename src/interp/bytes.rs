//! The byte built-ins of decision 389: `Bytes[n]` storage, byte borrows, and the bytes of a `Str`.
//! A borrow of bytes is a `Place` rooted at `Root::Span`: its `(object, offset, length)` names the
//! range, so a slice is a place too, and every access goes through the object's byte vector.

use std::sync::Arc as Rc;

use super::*;
use crate::syntax::{BytesOp, IntTy, Lane, WordOp};

/// Panic messages are static, so native code can state the same text (no runtime values); an
/// index past the end is `trigger_bounds`'s, whose root halt names the index and length.
const SLICE_OOB: &str = "slice out of bounds";
const PUT_OOB: &str = "put does not fit";
const WINDOW_OOB: &str = "window out of bounds";
const COPY_LEN: &str = "copy between views of different lengths";

/// The `usize` a byte built-in returns for a length or an index.
pub(super) fn usize_val<'p>(n: usize) -> Value<'p> {
    Value::Fixed(IntTy::Usize, n as i128)
}

/// The integer value of an index, length, or byte count.
pub(super) fn int_arg(v: &Value<'_>) -> R<i128> {
    match v {
        Value::Int(n) => Ok(i128::from(*n)),
        Value::Fixed(_, n) => Ok(*n),
        _ => ill("a byte built-in takes an integer"),
    }
}

/// The `u8` a byte built-in writes.
fn byte_arg(v: &Value<'_>) -> R<u8> {
    match v {
        Value::Fixed(IntTy::U8, n) => Ok(*n as u8),
        // An unsuffixed literal stays `Int` at runtime; R-IntLit already range-checked it as `u8`.
        Value::Int(n) => Ok(*n as u8),
        _ => ill("a byte built-in takes a `u8`"),
    }
}

/// The `size(lane)` bytes of lane `x`, least significant first (a float lane's bits): the image
/// a little-endian window stores and `simd_bitcast` rereads.
pub(super) fn lane_le(lane: Lane, x: i128) -> impl Iterator<Item = u8> {
    let le = (x as u128).to_le_bytes();
    le.into_iter().take(lane.bytes() as usize)
}

/// The lane of type `lane` whose bytes, least significant first, are `le`.
pub(super) fn lane_from_le(lane: Lane, le: &[u8]) -> i128 {
    let mut b = [0u8; 16];
    b[..le.len()].copy_from_slice(le);
    let u = u128::from_le_bytes(b);
    match lane {
        Lane::Int(it) => it.wrap(u as i128),
        Lane::Float(_) => u as i128,
    }
}

/// The exact number of arguments, taken in order.
fn arr<'p, const N: usize>(vals: Vec<Value<'p>>) -> R<[Value<'p>; N]> {
    vals.try_into()
        .or_else(|_| ill("a byte built-in is applied to the wrong number of arguments"))
}

/// Where a byte borrow's bytes live: a `Bytes` object's byte vector, or the `u8` slots of a raw
/// allocation that `slice_bytes` views (read-only) or `slice_bytes_mut` views (read and write).
#[derive(Clone, Copy)]
pub(super) enum ByteSrc {
    Obj(Id),
    Raw(Id),
}

/// Where a byte write lands (`span_mut_arg`): its bytes, and, for a `Bytes` object, the place
/// holding it when known, which the write stamps (frozen-referent, `stamp_bytes`).
pub(super) struct ByteSink<'p> {
    src: ByteSrc,
    home: Option<Place<'p>>,
}

/// What `span_walk` finds: the range `span_of` names, the place the walk reduced the borrow's
/// to when it followed a reference or entered a box, and the zone it ended in.
type SpanWalk<'p> = (ByteSrc, usize, usize, Option<Place<'p>>, Zone);

impl<'a, 'p, 't> M<'a, 'p, 't> {
    /// A byte built-in's operand walk ended at `slot`: its source's tag is the walk's now
    /// (`Na::span_via`).
    fn na_span_via(&self, slot: Slot) {
        if !self.na.watching() {
            return;
        }
        let key = match slot {
            Slot::Span(o, ..) | Slot::Whole(o) => (false, o),
            Slot::RawSlice(a, ..) => (true, a),
            s => match self.slot_val(s) {
                Some(&Value::Obj(o)) => (false, o),
                _ => return,
            },
        };
        self.na.span_via(key, self.via.get());
    }

    /// A byte built-in accesses `src`: through the tag its operand's walk ended in
    /// (`Na::span_use`).
    fn na_span_use(&self, src: ByteSrc) {
        if !self.na.watching() {
            return;
        }
        let key = match src {
            ByteSrc::Obj(o) => (false, o),
            ByteSrc::Raw(a) => (true, a),
        };
        self.via
            .set(self.na.span_use(key).unwrap_or(super::alias::UNKNOWN));
    }

    /// A shared view of static bytes `b`: a `b"…"` literal's, or a `Str`'s (`str_bytes`). One
    /// `Bytes` object per distinct contents, made at first use and never freed, whose bytes count
    /// against no limit, as native code's read-only global's do not (decision 4298).
    pub(super) fn static_bytes(&mut self, b: &[u8]) -> Value<'p> {
        let o = match self.statics.get(b) {
            Some(&o) => o,
            None => {
                let o = self.new_obj(ObjKind::Bytes, Vec::new(), Vec::new(), None);
                self.objs[o].bytes = b.to_vec();
                self.statics.insert(b.to_vec(), o);
                o
            }
        };
        let a = Access::unstamped(false);
        Value::Ref(Rc::new(Place::at(Root::Span(o, 0, b.len()))), a)
    }

    /// The byte range a borrow with access `a` names: `(source, offset, length)`. A borrow of a
    /// whole `Bytes` names all of it; `slice_bytes`'s view names the `u8` slots of its slice
    /// (decision 4031). Its walk is a use of the borrow (frozen-referent).
    pub(super) fn span_of(&self, p: &Place<'p>, a: Access) -> R<(ByteSrc, usize, usize)> {
        let (src, off, len, _, _) = self.span_walk(p, a)?;
        Ok((src, off, len))
    }

    /// `span_of`, with the place its walk reduced `p` to when it followed a reference or entered
    /// a box, and the zone it ended in.
    fn span_walk(&self, p: &Place<'p>, a: Access) -> R<SpanWalk<'p>> {
        let mut zone = self.through(Zone::OPEN, a);
        let (slot, deeper) = self.walk_in(p, None, &mut zone)?;
        self.na_span_via(slot);
        let o = match slot {
            Slot::Span(o, off, len) => {
                self.check_obj(o)?;
                return Ok((ByteSrc::Obj(o), off, len, deeper, zone));
            }
            Slot::RawSlice(a, k, n) => return Ok((ByteSrc::Raw(a), k, n, deeper, zone)),
            Slot::Whole(o) => o,
            s => {
                if let Slot::Raw(a, k) = s {
                    self.raw_init(a, k)?;
                }
                match self.slot_val(s) {
                    Some(Value::Obj(o)) => *o,
                    Some(_) => return ill("a byte built-in takes a `Bytes`"),
                    None => return viol(Monitor::ObjectLiveness, "a moved-out place is read"),
                }
            }
        };
        self.check_obj(o)?;
        if !matches!(self.objs[o].kind, ObjKind::Bytes) {
            return ill("a byte built-in takes a `Bytes`");
        }
        let len = self.objs[o].bytes.len();
        Ok((ByteSrc::Obj(o), 0, len, deeper, zone))
    }

    /// Bytes `off .. off + n` of `src`, each read as `byte_at` reads it: recorded for the race
    /// monitor, a raw slot checked live and initialised as a borrow's use of it is.
    pub(super) fn read_span(&mut self, src: ByteSrc, off: usize, n: usize) -> R<Vec<u8>> {
        self.na_span_use(src);
        match src {
            ByteSrc::Obj(o) => {
                self.bytes_access(o, off, n, Acc::Read)?;
                Ok(self.objs[o].bytes[off..off + n].to_vec())
            }
            ByteSrc::Raw(a) => {
                let mut out = Vec::with_capacity(n);
                for i in off..off + n {
                    self.raw_access(a, i, RawUse::Borrow)?;
                    self.raw_init(a, i)?;
                    self.race(Slot::Raw(a, i), Acc::Read)?;
                    let b = self.slot_val(Slot::Raw(a, i)).expect("initialised above");
                    out.push(byte_arg(b)?);
                }
                Ok(out)
            }
        }
    }

    /// Writes `data` at bytes `off ..` of `to`, each byte as `byte_set` writes it: recorded for
    /// the race monitor, a raw slot checked live (a write initialises it, as `ptr_write` does),
    /// a `Bytes` object's stamped with its home (`stamp_bytes`).
    pub(super) fn write_span(&mut self, to: ByteSink<'p>, off: usize, data: &[u8]) -> R<()> {
        self.na_span_use(to.src);
        match to.src {
            ByteSrc::Obj(o) => {
                self.bytes_access(o, off, data.len(), Acc::Write)?;
                self.objs[o].bytes[off..off + data.len()].copy_from_slice(data);
                self.stamp_bytes(o, to.home)?;
            }
            ByteSrc::Raw(a) => {
                for (i, b) in (off..).zip(data) {
                    self.raw_access(a, i, RawUse::Borrow)?;
                    self.race(Slot::Raw(a, i), Acc::Write)?;
                    self.raw_put(
                        a,
                        i,
                        Value::Fixed(IntTy::U8, i128::from(*b)),
                        "a byte write",
                    )?;
                }
            }
        }
        Ok(())
    }

    /// The length of a `Str` or a borrow of bytes, the values a `requires` may take the `len`
    /// of besides a field path's; `None` for any other value.
    pub(super) fn byte_len(&self, v: &Value<'p>) -> R<Option<usize>> {
        Ok(match v {
            Value::Str(s) => Some(s.len()),
            Value::Ref(p, _) => match p.root {
                // A span place has no path (`walk_in`).
                Root::Span(_, _, n) => Some(n),
                // A slice view's `len` is its own field path (`walk_in`).
                Root::RawSlice(..) => None,
                _ => match self.peek(p)? {
                    Value::Obj(o) if matches!(self.objs[o].kind, ObjKind::Bytes) => {
                        Some(self.objs[o].bytes.len())
                    }
                    _ => None,
                },
            },
            _ => None,
        })
    }

    /// The access and byte range of a borrow argument.
    pub(super) fn span_arg(&self, v: &Value<'p>) -> R<(Access, ByteSrc, usize, usize)> {
        let Value::Ref(p, a) = v else {
            return ill("a byte built-in takes a borrow of `Bytes`");
        };
        let (src, off, len) = self.span_of(p, *a)?;
        Ok((*a, src, off, len))
    }

    /// Like `span_arg`, for a built-in that writes: the borrow must be `&mut`. A `Bytes` object
    /// is held where the borrow's walk ended, or, for a span, where it was cut (`home`).
    pub(super) fn span_mut_arg(&self, v: &Value<'p>) -> R<(ByteSink<'p>, usize, usize)> {
        let Value::Ref(p, a) = v else {
            return ill("a byte built-in takes a borrow of `Bytes`");
        };
        let (src, off, len, deeper, _) = self.span_walk(p, *a)?;
        if !a.write {
            return ill("a byte write through a shared borrow");
        }
        let home = match src {
            ByteSrc::Obj(o) => match deeper.as_ref().map_or(p.root, |q| q.root) {
                Root::Span(..) => self.home(o),
                _ => Some(deeper.unwrap_or_else(|| Place::clone(p))),
            },
            ByteSrc::Raw(_) => None,
        };
        Ok((ByteSink { src, home }, off, len))
    }

    /// The bytes of a `Str` argument.
    fn str_arg(v: Value<'p>) -> R<Rc<str>> {
        match v {
            Value::Str(s) => Ok(s),
            _ => ill("a byte built-in takes a `Str`"),
        }
    }

    /// `bytes_new(n)`.
    pub(super) fn bytes_new(&mut self, vals: Vec<Value<'p>>) -> R<Mode<'p>> {
        let [n] = arr(vals)?;
        let n = int_arg(&n)?;
        if !(0..=BYTES_MAX).contains(&n) {
            return ill(format!("`bytes` length {n} is outside `0..={BYTES_MAX}`"));
        }
        Ok(Mode::Ret(Value::Obj(self.new_bytes(n as usize)?)))
    }

    /// An out-of-range byte op: a panic site panics through its `Panic`; the proved form,
    /// written without one, fires the `fact` monitor: the entry facts the checker relied on
    /// were false (R-EntryFact).
    fn byte_trap(&mut self, op: BytesOp, caps: &[Id], msg: &str, env: Env<'p>) -> R<Mode<'p>> {
        if caps.is_empty() && op.proved().is_some() {
            return viol(
                Monitor::Fact,
                format!("`{}`: {msg}, which its entry facts ruled out", op.name()),
            );
        }
        self.trigger_panic(caps, msg, env)
    }

    /// `byte_trap` for index `i` past the end `len`, whose root halt names both
    /// (`trigger_bounds`).
    fn byte_bounds(
        &mut self,
        op: BytesOp,
        caps: &[Id],
        (i, len): (i128, usize),
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        if caps.is_empty() {
            return self.byte_trap(op, caps, OOB, env);
        }
        self.trigger_bounds(caps, i, len as i128, env)
    }

    /// The byte-built-in dispatch: each arm takes its arguments in declaration order.
    pub(super) fn bytes_op(
        &mut self,
        op: BytesOp,
        caps: Vec<Id>,
        vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let v = match op {
            BytesOp::Len => {
                let [b] = arr(vals)?;
                let (_, _, _, len) = self.span_arg(&b)?;
                usize_val(len)
            }
            BytesOp::At => {
                let [b, i] = arr(vals)?;
                let (_, src, off, len) = self.span_arg(&b)?;
                let i = int_arg(&i)?;
                if !(0..len as i128).contains(&i) {
                    return self.byte_bounds(op, &caps, (i, len), env);
                }
                let got = self.read_span(src, off + i as usize, 1)?;
                Value::Fixed(IntTy::U8, i128::from(got[0]))
            }
            BytesOp::Set => {
                let [b, i, v] = arr(vals)?;
                let (o, off, len) = self.span_mut_arg(&b)?;
                let i = int_arg(&i)?;
                let v = byte_arg(&v)?;
                if !(0..len as i128).contains(&i) {
                    return self.byte_bounds(op, &caps, (i, len), env);
                }
                self.write_span(o, off + i as usize, &[v])?;
                Value::Unit
            }
            BytesOp::Get => {
                let [b, i] = arr(vals)?;
                let (_, src, off, len) = self.span_arg(&b)?;
                let i = int_arg(&i)?;
                let got = match (0..len as i128).contains(&i) {
                    true => Some(self.read_span(src, off + i as usize, 1)?[0]),
                    false => None,
                };
                let got = got.map(|b| Value::Fixed(IntTy::U8, i128::from(b)));
                self.option_val(Ty::Fixed(IntTy::U8), got)
            }
            BytesOp::Put => {
                let [b, i, v] = arr(vals)?;
                let (o, off, len) = self.span_mut_arg(&b)?;
                let i = int_arg(&i)?;
                let v = byte_arg(&v)?;
                let fits = (0..len as i128).contains(&i);
                if fits {
                    self.write_span(o, off + i as usize, &[v])?;
                }
                Value::Bool(fits)
            }
            BytesOp::Slice | BytesOp::SliceMut => {
                let [b, lo, hi] = arr(vals)?;
                let Value::Ref(p, a) = &b else {
                    return ill("a byte built-in takes a borrow of `Bytes`");
                };
                let (a, (src, off, len, _, zone)) = (*a, self.span_walk(p, *a)?);
                // The span names `o` but not where it lives: record that (storage.rs).
                if let ByteSrc::Obj(o) = src {
                    self.bytes_base(p, o)?;
                }
                let (lo, hi) = (int_arg(&lo)?, int_arg(&hi)?);
                if op == BytesOp::SliceMut && !a.write {
                    return ill("`slice_mut` takes a `&mut Bytes`");
                }
                if !(lo >= 0 && lo <= hi && hi <= len as i128) {
                    return self.byte_trap(op, &caps, SLICE_OOB, env);
                }
                let (lo, hi) = (lo as usize, hi as usize);
                let root = match src {
                    ByteSrc::Obj(o) => Root::Span(o, off + lo, hi - lo),
                    ByteSrc::Raw(r) => Root::RawSlice(r, off + lo, hi - lo),
                };
                // A `slice` is a shared view whatever its argument's access; `slice_mut` keeps
                // `&mut`. Either is a borrow made now, as `&*b` is: past a handle it freezes
                // nothing.
                let mut place = Place::at(root);
                place.via = p.via;
                let a = self.access_in(&place, a.write && op == BytesOp::SliceMut, zone);
                Value::Ref(Rc::new(place), a)
            }
            BytesOp::StrLen => {
                let [s] = arr(vals)?;
                usize_val(Self::str_arg(s)?.len())
            }
            BytesOp::StrByte => {
                let [s, i] = arr(vals)?;
                let s = Self::str_arg(s)?;
                let i = int_arg(&i)?;
                if !(0..s.len() as i128).contains(&i) {
                    return self.byte_bounds(op, &caps, (i, s.len()), env);
                }
                Value::Fixed(IntTy::U8, i128::from(s.as_bytes()[i as usize]))
            }
            BytesOp::StrBytes => {
                let [s] = arr(vals)?;
                let s = Self::str_arg(s)?;
                self.static_bytes(s.as_bytes())
            }
            BytesOp::PutStr => {
                let [d, at, s] = arr(vals)?;
                let (o, off, len) = self.span_mut_arg(&d)?;
                let at = int_arg(&at)?;
                let s = Self::str_arg(s)?;
                let n = s.len();
                if !(at >= 0 && at + n as i128 <= len as i128) {
                    return self.trigger_panic(&caps, PUT_OOB, env);
                }
                let at = at as usize;
                self.pay_bytes(n)?;
                self.write_span(o, off + at, s.as_bytes())?;
                usize_val(at + n)
            }
            BytesOp::PutBytes => {
                let [d, at, src] = arr(vals)?;
                let (o, off, len) = self.span_mut_arg(&d)?;
                let at = int_arg(&at)?;
                let (_, so, soff, slen) = self.span_arg(&src)?;
                if !(at >= 0 && at + slen as i128 <= len as i128) {
                    return self.trigger_panic(&caps, PUT_OOB, env);
                }
                let at = at as usize;
                let bytes = self.read_span(so, soff, slen)?;
                self.pay_bytes(slen)?;
                self.write_span(o, off + at, &bytes)?;
                usize_val(at + slen)
            }
            BytesOp::Copy => {
                let [d, src] = arr(vals)?;
                let (o, off, len) = self.span_mut_arg(&d)?;
                let (_, so, soff, slen) = self.span_arg(&src)?;
                if slen != len {
                    return self.byte_trap(op, &caps, COPY_LEN, env);
                }
                let bytes = self.read_span(so, soff, slen)?;
                self.pay_bytes(slen)?;
                self.write_span(o, off, &bytes)?;
                Value::Unit
            }
            // Reads no byte: the view's first byte in storage.rs's address model.
            BytesOp::AlignOffset => {
                let [b, n] = arr(vals)?;
                let Value::Ref(p, a) = &b else {
                    return ill("a byte built-in takes a borrow of `Bytes`");
                };
                let (src, off, _, deeper, _) = self.span_walk(p, *a)?;
                let addr = match src {
                    ByteSrc::Obj(o) => self.bytes_base_at(deeper.as_ref().unwrap_or(p), o) + off,
                    ByteSrc::Raw(r) => self.ptr_addr(r, off),
                };
                let n = usize::try_from(int_arg(&n)?).map_or(1, |n| n.max(1));
                usize_val((n - addr % n) % n)
            }
            BytesOp::MapBytes => {
                let [f] = arr(vals)?;
                let f = self.fd_of(&f)?;
                match &self.fds[f] {
                    Desc::File(OpenFile {
                        snapshot: Some(o), ..
                    }) => {
                        let o = *o;
                        let len = self.objs[o].bytes.len();
                        let a = Access::unstamped(false);
                        Value::Ref(Rc::new(Place::at(Root::Span(o, 0, len))), a)
                    }
                    _ => self.static_bytes(&[]),
                }
            }
        };
        Ok(Mode::Ret(v))
    }

    /// The borrowed bytes as trace text, each byte outside well-formed UTF-8, and each NUL, as
    /// U+FFFD (`trace_text`): what the root `Stderr`'s `write_bytes` (decision 4185) and an
    /// `event` of bytes (decision 4509) trace.
    pub(super) fn bytes_text(&mut self, vals: Vec<Value<'p>>) -> R<String> {
        let [v] = arr(vals)?;
        let (_, src, off, len) = self.span_arg(&v)?;
        let bytes = self.read_span(src, off, len)?;
        self.pay_bytes(bytes.len())?;
        Ok(trace_text(&bytes))
    }

    /// The root `Stdout`'s ops (decision 4030): `write` of a `Str` and `write_bytes` and
    /// `try_write` of a byte borrow append their bytes to the run's output, each byte read as
    /// `byte_at` reads it. The output is captured, so no write fails: `try_write` answers `Ok`
    /// (decision 14690).
    pub(super) fn stdout_op(&mut self, op: &str, vals: Vec<Value<'p>>) -> R<Value<'p>> {
        let [v] = arr(vals)?;
        let bytes = match op {
            "write" => Self::str_arg(v)?.as_bytes().to_vec(),
            "write_bytes" | "try_write" => {
                let (_, src, off, len) = self.span_arg(&v)?;
                self.read_span(src, off, len)?
            }
            _ => return ill(format!("`Stdout` has no op `{op}`")),
        };
        self.pay_bytes(bytes.len())?;
        self.stdout.extend_from_slice(&bytes);
        Ok(self.unit_or_ok(op))
    }

    /// What a root stream's op `op` answers: `Ok(())` for `try_write`, which a captured stream
    /// never fails, else `()`.
    pub(super) fn unit_or_ok(&mut self, op: &str) -> Value<'p> {
        match op {
            "try_write" => self.result_val([Ty::Unit, Ty::Int], Ok(Value::Unit)),
            _ => Value::Unit,
        }
    }

    /// `load_be<T>[p](b, at)` and the other word built-ins: the `size_of(T)` bytes at `at`,
    /// most significant first (`_be`) or last (`_le`), assembled into a `T` or split from a
    /// store's `v`, each range read or written once as `byte_at` and `byte_set` do. A vector
    /// `T = Simd[n] τ` is `n` such lanes of `size(τ)` bytes in a row (a float lane its bits),
    /// its window read or written once too. Out of range, a `[p]` form panics; the proved form
    /// fires the `fact` monitor (R-EntryFact).
    pub(super) fn word_op(
        &mut self,
        op: WordOp,
        targs: &'p [(Ty, Span)],
        caps: Vec<Id>,
        mut vals: Vec<Value<'p>>,
        env: Env<'p>,
    ) -> R<Mode<'p>> {
        let stored = if op.stores() { vals.pop() } else { None };
        let ty = targs.first().map(|(t, _)| subst_ty_env(t, &env));
        // The lane type, the lane count (`None`: a scalar), and the stored lanes.
        let (lane, count, xs): (Lane, Option<usize>, Vec<i128>) = match (ty.as_deref(), &stored) {
            (Some(&Ty::Fixed(it)), None) => (Lane::Int(it), None, Vec::new()),
            (Some(&Ty::Fixed(it)), Some(v)) => (Lane::Int(it), None, vec![int_arg(v)?]),
            (None, Some(v @ Value::Fixed(it, _))) => (Lane::Int(*it), None, vec![int_arg(v)?]),
            (Some(Ty::Simd(n, lane)), None) => (*lane, Some(n.known() as usize), Vec::new()),
            (_, Some(Value::Simd(lane, xs))) => (*lane, Some(xs.len()), xs.to_vec()),
            _ => {
                return ill(format!(
                    "`{}` takes a fixed-width integer or `Simd` type",
                    op.name()
                ));
            }
        };
        let w = lane.bytes() as usize;
        let n = w * count.unwrap_or(1);
        let [b, at] = arr(vals)?;
        let at = int_arg(&at)?;
        let fits = |len: usize| at >= 0 && at + n as i128 <= len as i128;
        if stored.is_some() {
            let (o, off, len) = self.span_mut_arg(&b)?;
            if !fits(len) {
                return self.word_trap(op, &caps, env);
            }
            let mut bytes = Vec::with_capacity(n);
            for x in xs {
                let mut lw: Vec<u8> = lane_le(lane, x).collect();
                if op.big() {
                    lw.reverse();
                }
                bytes.extend(lw);
            }
            let at = off + at as usize;
            self.write_span(o, at, &bytes)?;
            return Ok(Mode::Ret(Value::Unit));
        }
        let bytes = if op.on_str() {
            let s = Self::str_arg(b)?;
            if !fits(s.len()) {
                return self.word_trap(op, &caps, env);
            }
            s.as_bytes()[at as usize..at as usize + n].to_vec()
        } else {
            let (_, src, off, len) = self.span_arg(&b)?;
            if !fits(len) {
                return self.word_trap(op, &caps, env);
            }
            self.read_span(src, off + at as usize, n)?.to_vec()
        };
        let xs = bytes.chunks(w).map(|c| {
            let mut le = c.to_vec();
            if op.big() {
                le.reverse();
            }
            lane_from_le(lane, &le)
        });
        let v = match (count, lane) {
            (None, Lane::Int(it)) => Value::Fixed(it, xs.into_iter().next().expect("one lane")),
            _ => Value::Simd(lane, xs.collect()),
        };
        Ok(Mode::Ret(v))
    }

    /// A word built-in's window past the end: `byte_trap` for a form that always has a proved
    /// counterpart.
    fn word_trap(&mut self, op: WordOp, caps: &[Id], env: Env<'p>) -> R<Mode<'p>> {
        if caps.is_empty() {
            return viol(
                Monitor::Fact,
                format!(
                    "`{}`: {WINDOW_OOB}, which its entry facts ruled out",
                    op.name()
                ),
            );
        }
        self.trigger_panic(caps, WINDOW_OOB, env)
    }
}

/// Bytes as trace text (decision 4185): well-formed UTF-8 as it is, every other byte, and every
/// NUL, one U+FFFD each, as the native runtime's `trace_text` writes them.
pub(super) fn trace_text(mut b: &[u8]) -> String {
    let mut out = String::with_capacity(b.len());
    loop {
        match std::str::from_utf8(b) {
            Ok(s) => {
                out.extend(s.chars().map(|c| if c == '\0' { '\u{FFFD}' } else { c }));
                return out;
            }
            Err(e) => {
                let (good, rest) = b.split_at(e.valid_up_to());
                let good = std::str::from_utf8(good).expect("valid up to here");
                out.extend(good.chars().map(|c| if c == '\0' { '\u{FFFD}' } else { c }));
                let bad = e.error_len().unwrap_or(rest.len());
                out.extend(std::iter::repeat_n('\u{FFFD}', bad));
                b = &rest[bad..];
            }
        }
    }
}
