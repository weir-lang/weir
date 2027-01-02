//! The module around the functions: every function's text from the walk, then the C `main`
//! that calls the entry and prints its result, the backing trampolines no code names left out,
//! and the module's header: layout types, intrinsic, runtime and foreign declarations, the
//! inline thread-local helpers, interned strings and data, and the metadata.

use super::*;
use crate::native::mir::StaticLinkage;

impl<'a> Emitter<'a> {
    pub(super) fn emit_program(&mut self) -> String {
        let prog = self.prog;
        let mut fns = String::new();
        let mut spans = Vec::with_capacity(prog.fns.len());
        // The entry's subprogram, which C `main`'s wraps.
        let mut entry_sub = None;
        for f in &prog.fns {
            let start = fns.len();
            let mut b = Body {
                f,
                text: Located::new(fns),
                next: 0,
                sub: None,
                states: FxMap::default(),
                byval: vec![false; f.locals.len()],
                slot: (0..f.locals.len() as u32).collect(),
            };
            self.emit_fn(&mut b);
            if prog.main.as_ref().is_some_and(|m| f.name == m.entry) {
                entry_sub = b.sub;
            }
            fns = b.text.out;
            fns.push('\n');
            spans.push(start..fns.len());
        }
        let main_at = fns.len();
        let mut c = Located::new(fns);
        match (&prog.main, self.library) {
            (Some(main), _) => self.emit_c_main(&mut c, main, entry_sub),
            (None, Some(lib)) => emit_hook(&mut c, lib.name, self.fn_attrs),
            (None, None) => unreachable!("a program with no `main` is a library"),
        }
        fns = c.out;
        let mut claims = String::new();
        self.claim_helper(&mut claims);
        let backings = (prog.fns.iter()).any(|f| f.name.starts_with("w.backing."));
        // Under debug locations each function keeps its subprogram, which names it, so the
        // names are read only for backings to leave out.
        let refs = (backings || self.meta.is_none())
            .then(|| share::Refs::new(&fns, &spans, main_at, &self.fn_index));
        let dead = match &refs {
            Some(refs) if backings => dead_backings(prog, refs),
            _ => vec![false; spans.len()],
        };
        let names: Vec<&str> = prog.fns.iter().map(|f| f.name.as_str()).collect();
        let shared = match (&self.meta, &refs) {
            (None, Some(refs)) => share::equal_fns(&names, &fns, &spans, refs, &dead),
            _ => vec![None; spans.len()],
        };
        let any_shared = shared.iter().any(Option::is_some);
        if any_shared || dead.iter().any(|&d| d) {
            let mut kept = String::with_capacity(fns.len());
            let bodies = (spans.iter().enumerate())
                .filter(|&(i, _)| !dead[i] && shared[i].is_none())
                .map(|(i, span)| (span.clone(), refs.as_ref().map(|r| &r.fns[i][..])))
                .chain([(main_at..fns.len(), refs.as_ref().map(|r| &r.main[..]))]);
            for (body, named) in bodies {
                match named.filter(|_| any_shared) {
                    Some(named) => {
                        share::push_renamed(&mut kept, &fns, body, named, &names, &shared)
                    }
                    None => kept.push_str(&fns[body]),
                }
            }
            fns = kept;
        }

        let mut out = String::with_capacity(fns.len() + 4096);
        ir!(out, "; ModuleID = 'weir'");
        // rt.c's `WeirArena` (`layout::ARENA_WORDS` pointers), `WeirPoolSlot` and `WeirPool`.
        let arena = ["ptr"; crate::layout::ARENA_WORDS].join(", ");
        ir!(out, "%WeirArena = type {{ {arena} }}");
        ir!(
            out,
            "%WeirPoolSlot = type {{ i32, i32, ptr, i64, i32, i32, i32, i32 }}"
        );
        ir!(
            out,
            "%WeirPool = type {{ ptr, i32, i32, i32, i32, ptr, ptr }}"
        );
        for id in self.layouts.ids() {
            let row = &self.layouts[id];
            // A reserved row never laid out has no value.
            if matches!(row.kind, LayoutKind::Pending) {
                continue;
            }
            let _ = write!(out, "{} = type {{ ", Ident(&row.name));
            match &row.kind {
                LayoutKind::Pending => {}
                LayoutKind::Struct { fields, .. } => {
                    if fields.is_empty() {
                        out.push_str("i8");
                    }
                    for (i, &t) in fields.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        let _ = write!(out, "{}", self.ir(t));
                    }
                    // A declared `align(N)` past the fields' alignment (`raise_align`).
                    let natural = fields.iter().map(|&t| self.layouts.type_layout(t).1);
                    push_align_member(&mut out, natural.max().unwrap_or(1), row.align);
                }
                &LayoutKind::Enum {
                    tag,
                    payload_offset,
                    payload_align,
                    ..
                } => {
                    // Then a declared `align(N)` past the natural alignment (`raise_align`),
                    // the payload where it was.
                    push_enum_members(&mut out, tag, payload_align, row.size - payload_offset);
                    push_align_member(&mut out, tag.bytes().max(payload_align), row.align);
                }
                &LayoutKind::Array { elem, len } => {
                    let _ = write!(out, "[{len} x {}]", self.ir(elem));
                }
            }
            out.push_str(" }\n");
        }
        ir!(out);
        let mut intrinsics: Vec<String> = self.intrinsics.iter().map(|i| i.decl()).collect();
        intrinsics.sort_unstable();
        for decl in intrinsics {
            ir!(out, "{decl}");
        }
        for &rt in &self.runtime {
            let (ret, params) = rt.sig();
            let params: Vec<&str> = params.iter().map(|p| p.decl()).collect();
            let (name, attrs) = (rt.name(), rt.decl_attrs());
            ir!(out, "declare {ret} @{name}({}){attrs}", params.join(", "));
        }
        // Externs of one symbol have one C type, so the first declares it for each; their calls
        // may write an address as a number or a pointer, which travel alike. An export's
        // definition is its declaration.
        let mut declared: BTreeSet<&str> = (self.prog.fns.iter())
            .filter(|f| f.roles.has(FnRoles::EXPORT))
            .map(|f| f.name.as_str())
            .collect();
        for f in &self.prog.foreign {
            let Some(sym) = f.sym.as_deref().filter(|&s| declared.insert(s)) else {
                continue;
            };
            let params: Vec<String> = (f.params.iter())
                .map(|&p| match p {
                    CPass::Plain(MirTy::Struct(LayoutId::VIEW)) => "ptr, i64".to_string(),
                    CPass::Plain(t) => match c_ext(t) {
                        Some(ext) => format!("{} {ext}", self.ir(t)),
                        None => self.ir(t).to_string(),
                    },
                    CPass::Nullable(_) => "ptr".to_string(),
                })
                .collect();
            let ret = match f.ret {
                CPass::Plain(MirTy::Unit) => "void".to_string(),
                CPass::Plain(t) => match c_ext(t).filter(|_| CALLEE_EXTENDS_RESULT) {
                    Some(ext) => format!("{ext} {}", self.ir(t)),
                    None => self.ir(t).to_string(),
                },
                CPass::Nullable(_) => "ptr".to_string(),
            };
            ir!(
                out,
                "declare {ret} @{}({}) nounwind",
                sym,
                params.join(", ")
            );
        }
        for s in &self.prog.statics {
            let thread = match s.thread {
                true => self.tls(),
                false => "",
            };
            let (head, init) = match s.linkage {
                StaticLinkage::Internal => ("internal ", " zeroinitializer"),
                // Its name is for the C code linked in with it, not for the library's host.
                StaticLinkage::Defined if self.library.is_some() => ("hidden ", " zeroinitializer"),
                StaticLinkage::Defined => ("", " zeroinitializer"),
                StaticLinkage::External => ("external ", ""),
            };
            ir!(
                out,
                "@{} = {head}{thread}global [{} x i8]{init}, align {}",
                s.sym,
                s.size,
                s.align
            );
        }
        if self.helpers.contains(&IrFn::Comm) {
            out.push_str(&comm_fast(self.tls()));
        }
        if self.cpu_word {
            ir!(out, "@weir_rt_cpu = external global i64");
        }
        // A drive's direct step is in its code whether or not its body's chain notes, where it
        // is dead once the note reads null.
        if self.helpers.contains(&IrFn::Direct)
            || (self.prog.fns.iter()).any(|f| f.step.as_ref().is_some_and(|s| s.notes))
        {
            out.push_str(&inner_note(&self.helpers, self.tls()));
        }
        for (id, s) in self.string_list.iter().enumerate() {
            let len = s.len() + 1;
            let _ = write!(
                out,
                "@.str.{id} = private unnamed_addr constant {{ i64, [{len} x i8] }} {{ i64 {}, [{len} x i8] c\"",
                s.len()
            );
            write_llvm_bytes(&mut out, s.as_bytes());
            ir!(out, "\\00\" }}, align 8");
        }
        for (id, b) in self.byte_list.iter().enumerate() {
            let _ = write!(
                out,
                "@.bytes.{id} = private unnamed_addr constant [{} x i8] c\"",
                b.len()
            );
            write_llvm_bytes(&mut out, b);
            ir!(out, "\", align 1");
        }
        for d in &self.data_list {
            ir!(out, "{d}");
        }
        ir!(out);
        out.push_str(&fns);
        out.push_str(&claims);
        if self.has_branch_weights {
            ir!(out);
            ir!(out, "!0 = !{{!\"branch_weights\", i32 1, i32 2000}}");
            ir!(out, "!1 = !{{!\"branch_weights\", i32 2000, i32 1}}");
        }
        if self.has_unpredictable {
            ir!(out, "!2 = !{{}}");
        }
        if let Some(meta) = self.meta.take() {
            ir!(out);
            meta.finish(&mut out);
        }
        out
    }

    fn tls(&self) -> &'static str {
        match self.library {
            Some(_) => TLS_LIBRARY,
            None => TLS_PROGRAM,
        }
    }

    /// C `main`: starts the runtime, calls the entry and prints its result. With debug
    /// locations it is an artificial subprogram at the entry's (`entry`) line, so the code LLVM
    /// inlines into it from the entry keeps its Weir lines (`Meta::wrapper`).
    fn emit_c_main(&mut self, s: &mut Located, main: &'a Main, entry: Option<Sub>) {
        let prog = self.prog;
        let sub = (self.meta.as_mut().zip(entry)).map(|(meta, of)| meta.wrapper("main", of, true));
        match sub {
            Some(sub) => ir!(
                s,
                "define i32 @main(i32 %argc, ptr %argv) {} !dbg !{} {{",
                self.fn_attrs,
                sub.id
            ),
            None => ir!(
                s,
                "define i32 @main(i32 %argc, ptr %argv) {} {{",
                self.fn_attrs
            ),
        }
        if let Some((meta, sub)) = self.meta.as_mut().zip(sub) {
            s.locate(meta.entry(sub));
        }
        ir!(s, "entry:");
        // A result in memory is written through `%out`, the first argument, not returned.
        let ret_ty = self.ret_ty(main.ret, FnShape::Fallible);
        let inline = ret_ty.value.is_none();
        let mut args = String::new();
        if inline {
            args.push_str("ptr %out");
        }
        for i in 0..main.cap_count {
            arg_sep(&mut args);
            if main.throw_idx == Some(i) {
                ir!(s, "  %throw_slot = alloca ptr, align 8");
                ir!(s, "  store ptr null, ptr %throw_slot, align 8");
                args.push_str("ptr %throw_slot");
            } else if main.exit_idx == Some(i) {
                // The root `Exit`'s slot: the code its `exit` raises (W-Root clause 4).
                ir!(s, "  %exit_slot = alloca i8, align 1");
                ir!(s, "  store i8 0, ptr %exit_slot, align 1");
                args.push_str("ptr %exit_slot");
            } else {
                args.push_str("ptr null");
            }
        }
        let init = if self.sealed {
            RtFn::InitSealed
        } else {
            RtFn::Init
        };
        self.call_rt(s, None, init, &[&"%argc", &"%argv"]);
        if self.confine {
            // After the runtime's own start, before `main`'s body (systems.md §26.4); an
            // unconfined binary has no call, so its link keeps none of the confinement code.
            self.call_rt(s, None, RtFn::Confine, &[&prog.authority.bits()]);
        }
        if inline {
            self.emit_alloca(s, "%out", main.ret);
        }
        ir!(s, "  %res = call {ret_ty} @{}({args})", main.entry);
        ir!(s, "  %unw = extractvalue {ret_ty} %res, 0");
        if !inline {
            ir!(s, "  %val = extractvalue {ret_ty} %res, 1");
        }
        let shown = if inline { "%out" } else { "%val" };
        if main.throw_idx.is_some() || main.exit_idx.is_some() {
            ir!(s, "  %is_unw = icmp ne ptr %unw, null");
            ir!(s, "  br i1 %is_unw, label %on_unw, label %on_ok");
            ir!(s, "on_unw:");
            if main.exit_idx.is_some() {
                ir!(s, "  %is_exit = icmp eq ptr %unw, %exit_slot");
                ir!(s, "  br i1 %is_exit, label %on_exit, label %on_throw");
                ir!(s, "on_exit:");
                ir!(s, "  %raised = load i8, ptr %exit_slot, align 1");
                self.call_rt(s, None, RtFn::Exit, &[&"%raised"]);
                ir!(s, "  unreachable");
                ir!(s, "on_throw:");
            }
            if main.throw_idx.is_some() {
                ir!(s, "  %msg = load ptr, ptr %throw_slot, align 8");
                self.call_rt(s, None, RtFn::Unwind, &[&"%msg"]);
            }
            ir!(s, "  unreachable");
            ir!(s, "on_ok:");
        }
        self.emit_main_print(s, main, shown, inline);
        ir!(s, "  ret i32 0");
        ir!(s, "}}");
    }

    /// `inline`: `val` is the address of a result that holds `Bytes`, so it is read in place.
    fn emit_main_print(&mut self, s: &mut Located, main: &'a Main, val: &str, inline: bool) {
        match &main.out {
            MainOut::Unit => self.call_rt(s, None, RtFn::OutUnit, &[]),
            MainOut::Int => self.call_rt(s, None, RtFn::OutInt, &[&val]),
            MainOut::Fixed(it) => {
                let ext = if it.bits() == 64 {
                    val
                } else {
                    let cast = if it.signed() { "sext" } else { "zext" };
                    ir!(s, "  %ext_val = {cast} {} {val} to i64", llvm_int_ty(*it));
                    "%ext_val"
                };
                let out = if it.signed() {
                    RtFn::OutInt
                } else {
                    RtFn::OutUint
                };
                self.call_rt(s, None, out, &[&ext]);
            }
            MainOut::Float(ft) => {
                let bits = match ft {
                    FloatTy::F64 => {
                        ir!(s, "  %float_bits = bitcast double {val} to i64");
                        "%float_bits"
                    }
                    FloatTy::F32 => {
                        ir!(s, "  %float_bits32 = bitcast float {val} to i32");
                        ir!(s, "  %float_bits = zext i32 %float_bits32 to i64");
                        "%float_bits"
                    }
                };
                let is_f32 = u8::from(*ft == FloatTy::F32);
                self.call_rt(s, None, RtFn::OutFloat, &[&bits, &is_f32]);
            }
            MainOut::Bool => self.call_rt(s, None, RtFn::OutBool, &[&val]),
            MainOut::Char => {
                ir!(s, "  %char_val = zext i32 {val} to i64");
                self.call_rt(s, None, RtFn::OutChar, &[&"%char_val"]);
            }
            MainOut::Str => self.call_rt(s, None, RtFn::OutStr, &[&val]),
            MainOut::Tag(tag) => {
                let ptr = self.intern_str(tag);
                self.call_rt(s, None, RtFn::OutTag, &[&ptr]);
            }
            MainOut::Enum(variants) => {
                let MirTy::Struct(id) = main.ret else {
                    unreachable!("an enum is a laid-out row")
                };
                let ety = self.ir(main.ret);
                let (t, discr) = match self.layouts[id].tag() {
                    // One variant: it is the one returned.
                    Tag::Implied => ("i8", "0"),
                    Tag::Stored(st) => {
                        let t = llvm_int_ty(st.int.int_ty());
                        if inline {
                            let _ = write!(
                                s,
                                "  %enum_tag = load {t}, ptr {val}, align {}",
                                st.int.bytes()
                            );
                            if let Some(range) = tag_range(st) {
                                let _ = write!(s, ", !range {range}");
                            }
                            ir!(s);
                        } else {
                            ir!(s, "  %enum_tag = extractvalue {ety} {val}, 0");
                        }
                        (t, "%enum_tag")
                    }
                    // The tag read is whether the pointer, the whole value, is null.
                    Tag::Null { .. } => {
                        if inline {
                            ir!(s, "  %enum_ptr = load ptr, ptr {val}, align 8");
                        } else {
                            ir!(s, "  %enum_word = extractvalue {ety} {val}, 0, 0");
                            ir!(s, "  %enum_ptr = inttoptr i64 %enum_word to ptr");
                        }
                        ir!(s, "  %enum_null = icmp eq ptr %enum_ptr, null");
                        ir!(s, "  %enum_tag = zext i1 %enum_null to i8");
                        ("i8", "%enum_tag")
                    }
                };
                let _ = write!(s, "  switch {t} {discr}, label %enum_out_end [");
                for (tag, _) in variants {
                    let _ = write!(s, " {t} {tag}, label %enum_out_{tag}");
                }
                ir!(s, " ]");
                for (tag, label) in variants {
                    let ptr = self.intern_str(label);
                    ir!(s, "enum_out_{tag}:");
                    self.call_rt(s, None, RtFn::OutTag, &[&ptr]);
                    ir!(s, "  br label %enum_out_end");
                }
                ir!(s, "enum_out_end:");
            }
            MainOut::Exit => {
                let ety = self.ir(main.ret);
                if inline {
                    ir!(
                        s,
                        "  %exit_code_p = getelementptr inbounds {ety}, ptr {val}, i32 0, i32 0"
                    );
                    ir!(s, "  %exit_code = load i8, ptr %exit_code_p, align 1");
                } else {
                    ir!(s, "  %exit_code = extractvalue {ety} {val}, 0");
                }
                self.call_rt(s, None, RtFn::Exit, &[&"%exit_code"]);
            }
            MainOut::Array { dims, elem } => {
                assert!(inline, "an array result is passed in memory");
                let tag: Box<dyn Display> = match &**elem {
                    MainOut::Tag(tag) => Box::new(self.intern_str(tag)),
                    _ => Box::new("null"),
                };
                let pairs: Vec<String> = (dims.iter())
                    .map(|(n, stride)| format!("i64 {n}, i64 {stride}"))
                    .collect();
                let ty = format!("[{} x i64]", 2 * dims.len());
                ir!(s, "  %dims = alloca {ty}, align 8");
                ir!(s, "  store {ty} [{}], ptr %dims, align 8", pairs.join(", "));
                let (depth, kind) = (dims.len(), elem_kind(elem));
                let args: [&dyn Display; 5] = [&val, &"%dims", &depth, &kind, &tag];
                self.call_rt(s, None, RtFn::OutArray, &args);
            }
        }
    }
}

/// `weir_rt_comm`'s hit test, inlined at each call: the calling thread's last (frame, comm area)
/// pair sits in thread-locals that `rt.c` defines, so a drive's repeated lookups of
/// one frame are a load and a compare. The miss path stores the pair here, not in `rt.c`:
/// `weir_rt_comm` is declared `memory(none)`, so a store inside it would be invisible to LLVM,
/// which could then forward a stale key across the call.
fn comm_fast(tls: &str) -> String {
    let hidden = if tls == TLS_LIBRARY { "hidden " } else { "" };
    format!(
        "@weir_rt_comm_key = external {hidden}{tls}global ptr\n\
         @weir_rt_comm_val = external {hidden}{tls}global ptr\n\
         {COMM_FAST}\n"
    )
}

const COMM_FAST: &str = "\
define internal ptr @weir.comm(ptr %frame, i64 %size, i64 %align) nounwind \"probe-stack\"=\"inline-asm\" alwaysinline {
  %k = load ptr, ptr @weir_rt_comm_key, align 8
  %hit = icmp eq ptr %k, %frame
  br i1 %hit, label %fast, label %slow
fast:
  %v = load ptr, ptr @weir_rt_comm_val, align 8
  ret ptr %v
slow:
  %s = call ptr @weir_rt_comm(ptr %frame, i64 %size, i64 %align)
  store ptr %frame, ptr @weir_rt_comm_key, align 8
  store ptr %s, ptr @weir_rt_comm_val, align 8
  ret ptr %s
}";

/// How an executable's thread-locals are reached: at an offset known once it is loaded.
const TLS_PROGRAM: &str = "thread_local(initialexec) ";
/// A library's: that offset is taken from the little storage a C library keeps for libraries
/// loaded late, which one Weir library uses up, so each access asks where they are.
const TLS_LIBRARY: &str = "thread_local ";

/// The runtime's way to the host's panic hook `<lib>_panic` (`weir_rt_host_panic` in rt.c):
/// whether the host has one, which it may lack, and has returned from it.
fn emit_hook(s: &mut Located, lib: &str, attrs: &str) {
    ir!(s, "declare extern_weak void @{lib}_panic(ptr, i64)");
    ir!(
        s,
        "@weir_rt_library = hidden constant [{} x i8] c\"{lib}\\00\"",
        lib.len() + 1
    );
    ir!(
        s,
        "define hidden i8 @weir_rt_host_panic(ptr %msg, i64 %len) {attrs} {{"
    );
    ir!(s, "  %some = icmp ne ptr @{lib}_panic, null");
    ir!(s, "  br i1 %some, label %has, label %none");
    ir!(s, "has:");
    ir!(s, "  call void @{lib}_panic(ptr %msg, i64 %len)");
    ir!(s, "  ret i8 1");
    ir!(s, "none:");
    ir!(s, "  ret i8 0");
    ir!(s, "}}");
}

/// The thread-locals of `INNER_FRAME`, and the helpers of them `helpers` uses.
fn inner_note(helpers: &BTreeSet<IrFn>, tls: &str) -> String {
    let mut ir = format!(
        "@{INNER_FRAME} = internal {tls}global ptr null, align 8\n\
         @{INNER_STEP} = internal {tls}global ptr null, align 8\n"
    );
    for (h, g) in [(IrFn::Inner, INNER_FRAME), (IrFn::InnerStep, INNER_STEP)] {
        if helpers.contains(&h) {
            let _ = write!(
                ir,
                "define internal ptr @{}() nounwind \"probe-stack\"=\"inline-asm\" alwaysinline {{\n  \
                 %p = load ptr, ptr @{g}, align 8\n  ret ptr %p\n}}\n",
                h.name()
            );
        }
    }
    if helpers.contains(&IrFn::Direct) {
        let _ = write!(
            ir,
            "define internal i8 @{}(ptr %f, ptr %frame, i8 %cancel) nounwind \"probe-stack\"=\"inline-asm\" alwaysinline {{\n  \
             %r = call i8 %f(ptr %frame, i8 %cancel)\n  ret i8 %r\n}}\n",
            IrFn::Direct.name()
        );
    }
    ir
}

/// Which of `prog`'s functions to leave out of the module: a backing trampoline
/// (`LowerCtx::backing_trampoline`, made wherever a frame might come from a user `Alloc`) that
/// no emitted code names, and every function only such left-out code named (its `free` clause).
/// Each function is `internal`, so one the module's text does not name is dead, as LLVM's
/// `globaldce` finds at `-O`; leaving these out spares `-O0` compiling them. `names` are the
/// functions each function's text and `main`'s name.
fn dead_backings(prog: &MirProgram, names: &share::Refs) -> Vec<bool> {
    let n = names.fns.len();
    let mut dead = vec![false; n];
    let backing = |i: usize| prog.fns[i].name.starts_with("w.backing.");
    // The functions `text` names, each once.
    let named =
        |text: &[share::Named]| -> BTreeSet<usize> { text.iter().map(|r| r.func).collect() };
    let mut refs: Vec<BTreeSet<usize>> = Vec::with_capacity(n);
    // How many functions other than itself, `main` counted, name each function.
    let mut namers = vec![0usize; n];
    for j in named(&names.main) {
        namers[j] += 1;
    }
    for (i, text) in names.fns.iter().enumerate() {
        let mut r = named(text);
        r.remove(&i);
        for &j in &r {
            namers[j] += 1;
        }
        refs.push(r);
    }
    let mut work: Vec<usize> = (0..n).filter(|&i| namers[i] == 0 && backing(i)).collect();
    while let Some(i) = work.pop() {
        dead[i] = true;
        for &j in &refs[i] {
            namers[j] -= 1;
            if namers[j] == 0 && !dead[j] {
                work.push(j);
            }
        }
    }
    dead
}

/// Whether a C callee extends a narrow result to 32 bits, so a `zeroext`/`signext` result may let
/// LLVM drop the caller's mask: Apple's arm64 and clang's x86-64 do; AAPCS64 leaves the upper
/// bits unspecified, and clang for AArch64 Linux returns `(uint8_t)x` with a bare `ret`.
const CALLEE_EXTENDS_RESULT: bool =
    !cfg!(all(target_arch = "aarch64", not(target_vendor = "apple")));

/// The extension C's ABI asks of the caller for a narrow integer or a `_Bool` (W-Link).
pub(super) fn c_ext(t: MirTy) -> Option<&'static str> {
    match t {
        MirTy::Bool => Some("zeroext"),
        MirTy::Fixed(it) if it.bits() < 32 => Some(if it.signed() { "signext" } else { "zeroext" }),
        _ => None,
    }
}

/// The form `weir_rt_out_array` (rt.c) prints an element of `main`'s array as.
fn elem_kind(elem: &MainOut) -> u8 {
    match elem {
        MainOut::Unit => 0,
        MainOut::Int => 1,
        MainOut::Fixed(it) if it.signed() => 1,
        MainOut::Fixed(_) => 2,
        MainOut::Float(_) => 3,
        MainOut::Bool => 4,
        MainOut::Char => 7,
        MainOut::Str => 5,
        MainOut::Tag(_) => 6,
        MainOut::Enum(_) | MainOut::Exit | MainOut::Array { .. } => {
            unreachable!("lowering prints no array of these")
        }
    }
}
