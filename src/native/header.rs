//! The C header of `weir build --lib --header` (systems.md §29.8): the exports' prototypes, the
//! structs they point to, the host's hook, and what the host promises, which no checker sees.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use crate::check::{HandleUse, Index};
use crate::prelude::HEAP;
use crate::syntax::{AMBIENT, FloatTy, FnDecl, IntTy, Mutability, SourceMap, Span, StructDecl, Ty};

/// What each header has, which the self-hosted `weir` reads too (selfhost/tool/header.weir).
const TEMPLATE: &str = include_str!("library.h");

/// The header of the library `name`, the exports of `prog`, or why there is none: a name in it is
/// one thing's for good, whatever else is exported.
pub fn text(prog: &Index<'_>, sm: &SourceMap, name: &str) -> Result<String, String> {
    let mut h = Header {
        prog,
        sm,
        lib: name,
        names: HashMap::new(),
        structs: Vec::new(),
        holds: 0,
        taken: HashSet::from([format!("{name}_panic")]),
        refused: None,
    };
    let exports = prog.program().fns.iter().filter_map(|f| f.export.clone());
    h.taken.extend(exports);
    let mut fns = String::new();
    for f in &prog.program().fns {
        if let Some(sym) = &f.export {
            h.function(f, sym, &mut fns);
        }
    }
    if let Some(why) = h.refused {
        return Err(why);
    }
    h.structs.sort();
    let mut body = String::new();
    let mut names: Vec<&String> = h.names.values().collect();
    names.sort();
    for s in &names {
        let _ = write!(body, "\ntypedef struct {s} {s};");
    }
    if !names.is_empty() {
        body.push('\n');
    }
    body.extend(h.structs.iter().map(|s| &*s.text));
    body.push_str(&fns);
    let mut out = String::new();
    for line in TEMPLATE.lines() {
        if line == "@body@" {
            out.push_str(&body);
            continue;
        }
        let line = (line.replace("@name@", name)).replace("@NAME@", &name.to_uppercase());
        let _ = writeln!(out, "{line}");
    }
    Ok(out)
}

struct Header<'a, 'p> {
    prog: &'a Index<'p>,
    sm: &'a SourceMap,
    lib: &'a str,
    /// The C name of each struct pointed to, by its type.
    names: HashMap<String, String>,
    taken: HashSet<String>,
    /// The first reason there is no header.
    refused: Option<String>,
    structs: Vec<Struct>,
    /// How deep what was last declared holds structs, one in another.
    holds: u32,
}

/// A struct of the header. Its place among the others is its type's alone, so that none moves when an
/// export is added: what one holds comes before it, and then they are as their declarations are.
#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Struct {
    holds: u32,
    file: String,
    line: u32,
    name: String,
    text: String,
}

impl Header<'_, '_> {
    fn function(&mut self, f: &FnDecl, sym: &str, out: &mut String) {
        let mut params = Vec::new();
        let mut held = Vec::new();
        let mut used = HashSet::new();
        let names: Vec<String> = (f.params.iter())
            .map(|p| self.c_name(&p.name, &mut used))
            .collect();
        for (p, name) in f.params.iter().zip(names) {
            match &p.ty {
                Ty::Borrow(m, v, _) if matches!(**v, Ty::Slice(_)) => {
                    let Ty::Slice(e) = &**v else { unreachable!() };
                    params.push(self.pointer(e, format!("*{name}"), *m == Mutability::Shared));
                    let len = self.c_name(&format!("{name}_len"), &mut used);
                    params.push(format!("size_t {len}"));
                }
                // C has no array of nothing.
                Ty::Borrow(m, a, _) if none_of(a) => {
                    let Ty::Array(_, e) = &**a else {
                        unreachable!()
                    };
                    params.push(self.pointer(e, format!("*{name}"), *m == Mutability::Shared));
                }
                // A pointer to an array is written as the array, which says how many there are.
                Ty::Borrow(m, a, _) if matches!(**a, Ty::Array(..)) => {
                    params.push(self.declare(a, name, *m == Mutability::Shared));
                }
                t => match self.prog.handle(t) {
                    Some((of, how)) => {
                        let what = match how {
                            HandleUse::Shared => "reads",
                            HandleUse::Exclusive => "changes",
                            HandleUse::Owned => "ends",
                        };
                        held.push(format!("It {what} the value of `{name}`."));
                        params.push(format!("{} {name}", self.handle(of)));
                    }
                    None => params.push(self.declare(t, name, false)),
                },
            }
        }
        if params.is_empty() {
            params.push("void".to_string());
        }
        let name = format!("{sym}({})", params.join(", "));
        let line = match self.prog.handed(&f.ret) {
            Some((of, maybe)) => {
                if maybe {
                    held.push("It answers a `handle` of 0 where there is none.".into());
                }
                format!("{} {name}", self.handle(of))
            }
            None => self.declare(&f.ret, name, false),
        };
        out.push('\n');
        let mut docs = self.docs(f.span);
        docs.extend(held.iter().map(String::as_str));
        out.push_str(&comment(&docs));
        let _ = writeln!(out, "{line};");
    }

    /// The C declaration of `name` as a `t`; `fixed`: C may not write it.
    fn declare(&mut self, t: &Ty, name: String, fixed: bool) -> String {
        let base = match t {
            Ty::Array(n, e) => {
                let n = n.value().expect("a checked array length");
                return self.declare(e, format!("{name}[{n}]"), fixed);
            }
            Ty::Ptr(_, to) => {
                let mark = if fixed { "*const " } else { "*" };
                return self.pointer(to, format!("{mark}{name}"), false);
            }
            Ty::Borrow(m, to, _) => {
                return self.pointer(to, format!("*{name}"), *m == Mutability::Shared);
            }
            Ty::Str => return format!("const char *{name}"),
            Ty::Never => return format!("__attribute__((noreturn)) void {name}"),
            Ty::Unit => "void".to_string(),
            Ty::Bool => "bool".to_string(),
            Ty::Int => "int64_t".to_string(),
            Ty::Fixed(it) => integer(*it).to_string(),
            Ty::Float(FloatTy::F32) => "float".to_string(),
            Ty::Float(FloatTy::F64) => "double".to_string(),
            Ty::Atomic(e) => return self.declare(e, name, fixed),
            Ty::Named(n, _, args) => {
                let s = self.prog.struct_decl(n).expect("C storage");
                self.structure(s, t, args)
            }
            _ => unreachable!("`{t}` crosses no export (R-ExportType)"),
        };
        format!("{}{base} {name}", if fixed { "const " } else { "" })
    }

    fn pointer(&mut self, to: &Ty, name: String, fixed: bool) -> String {
        let mut of = to;
        while let Ty::Array(_, e) = of {
            of = e;
        }
        // What C could not end it has no layout of, nor of an array of them.
        if let Ty::Named(n, _, args) = of
            && !self.prog.c_plain(of)
        {
            let (of, _) = self.named(n, of, args, "_opaque");
            return format!("{}{of} {name}", if fixed { "const " } else { "" });
        }
        let name = match to {
            Ty::Array(..) => format!("({name})"),
            _ => name,
        };
        // A pointer asks for no more than the name, but C has an array only of what it has read.
        let holds = self.holds;
        let said = self.declare(to, name, fixed);
        if !matches!(to, Ty::Array(..)) {
            self.holds = holds;
        }
        said
    }

    /// `name` for a parameter or a member, with a `_` behind it until C and C++ can take it: it is
    /// no word of theirs, no name of the library's types' and none in `used`.
    fn c_name(&self, name: &str, used: &mut HashSet<String>) -> String {
        let mut name = name.to_string();
        let own = format!("{}_", self.lib);
        if name.starts_with(&own) || is_taken(&name) {
            name.push('_');
        }
        while !used.insert(name.clone()) {
            name.push('_');
        }
        name
    }

    /// The name of the handles of a `t`: C has no more of it than which one it is.
    fn handle(&mut self, t: &Ty) -> String {
        let Ty::Named(n, _, args) = t else {
            unreachable!("a handle is of a struct or an enum")
        };
        let (name, new) = self.named(n, t, args, "");
        if new {
            let at = match self.prog.struct_decl(n) {
                Some(s) => s.span,
                None => self.prog.enum_decl(n).expect("an exported type").span,
            };
            let about = comment(&self.docs(at));
            let text = format!("\n{about}struct {name} {{\n    uint64_t handle;\n}};\n");
            self.write(1, at, &name, text);
        }
        name
    }

    fn write(&mut self, holds: u32, at: Span, name: &str, text: String) {
        let (file, at, _) = self.sm.range(at);
        self.structs.push(Struct {
            holds,
            file: self.sm.name(file).to_string(),
            line: at.line,
            name: name.to_string(),
            text,
        });
    }

    /// The C name of the type `t`, `n` at `args`, before `end`, and whether this is the first time
    /// it is asked. `_` is the heap to an export.
    fn named(&mut self, n: &str, t: &Ty, args: &[Ty], end: &str) -> (String, bool) {
        let key = format!("{}{end}", t.subst_region(AMBIENT, HEAP));
        if let Some(n) = self.names.get(&key) {
            return (n.clone(), false);
        }
        let path = self.sm.surface_name(n).unwrap_or(n);
        let mut name = format!("{}_{}", self.lib, path.rsplit("::").next().unwrap_or(path));
        for a in args {
            let word: String = (a.to_string().chars())
                .filter(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            let _ = write!(name, "_{word}");
        }
        name.push_str(end);
        if !self.taken.insert(name.clone()) {
            self.refused.get_or_insert_with(|| {
                format!(
                    "the header would call two things `{name}`: give one of them another name, an export by `link \"…\"`"
                )
            });
        }
        self.names.insert(key, name.clone());
        (name, true)
    }

    /// The name of the struct `s` at `args`, the type `t`, whose members it writes the first time.
    fn structure(&mut self, s: &StructDecl, t: &Ty, args: &[Ty]) -> String {
        let (name, new) = self.named(&s.name, t, args, "");
        if !new {
            let known = self.structs.iter().find(|s| s.name == name);
            self.holds = self.holds.max(known.map_or(0, |s| s.holds));
            return name;
        }
        let around = std::mem::take(&mut self.holds);
        let fields = (self.prog.fields_at(&s.name, args)).expect("a struct");
        let mut body = String::new();
        let mut laid = format!("sizeof({name}) == {}", self.prog.layout(t).0);
        let mut end = 0usize;
        let mut used = HashSet::new();
        for (p, t) in s.fields.iter().zip(&fields) {
            if none_of(t) && !std::ptr::eq(p, s.fields.last().expect("a field")) {
                self.refused.get_or_insert_with(|| {
                    format!("the header cannot say `{name}`: its `{}` has no elements, which C++ takes at the end of a struct alone", p.name)
                });
            }
            let atomic = if matches!(t, Ty::Atomic(_)) {
                " /* atomic */"
            } else {
                ""
            };
            // A member of no size is GNU's, which this says to a compiler that asks for the standard's.
            let gnu = if none_of(t) { "__extension__ " } else { "" };
            let field = self.c_name(&p.name, &mut used);
            let (size, align) = self.prog.layout(t);
            let at = end.next_multiple_of(align);
            end = at + size;
            let _ = write!(laid, "\n    && offsetof({name}, {field}) == {at}");
            let _ = writeln!(body, "    {gnu}{};{atomic}", self.declare(t, field, false));
        }
        let align = match &s.align {
            Some(a) => format!(" __attribute__((aligned({})))", a.n),
            None => String::new(),
        };
        let holds = self.holds + 1;
        self.write(
            holds,
            s.span,
            &name,
            format!(
                "\nstruct {name} {{\n{body}}}{align};\nWEIR_{}_LAID({laid});\n",
                self.lib.to_uppercase()
            ),
        );
        self.holds = around.max(holds);
        name
    }

    /// The `///` lines above the item at `span`.
    fn docs(&self, span: Span) -> Vec<&str> {
        let (file, at, _) = self.sm.range(span);
        let text = self.sm.text(file).unwrap_or_default();
        let above: Vec<&str> = text.lines().take(at.line as usize - 1).collect();
        let mut docs: Vec<&str> = (above.iter().rev())
            .map(|l| l.trim())
            .skip_while(|l| l.starts_with("#["))
            .map_while(|l| l.strip_prefix("///"))
            .map(str::trim)
            .collect();
        docs.reverse();
        docs
    }
}

/// `lines` as a comment, nothing where there are none; no word of them starts or ends one.
fn comment(lines: &[&str]) -> String {
    let text = lines
        .join("\n * ")
        .replace("/*", "/ *")
        .replace("*/", "* /");
    match lines.is_empty() {
        true => String::new(),
        false => format!("/* {text} */\n"),
    }
}

/// Whether `t` is an array that holds nothing.
fn none_of(t: &Ty) -> bool {
    matches!(t, Ty::Array(n, e) if n.value() == Some(0) || none_of(e))
}

fn integer(t: IntTy) -> &'static str {
    match t {
        IntTy::I8 => "int8_t",
        IntTy::I16 => "int16_t",
        IntTy::I32 => "int32_t",
        IntTy::I64 => "int64_t",
        IntTy::Isize => "ptrdiff_t",
        IntTy::U8 => "uint8_t",
        IntTy::U16 => "uint16_t",
        IntTy::U32 => "uint32_t",
        IntTy::U64 => "uint64_t",
        IntTy::Usize => "size_t",
    }
}

/// What a function, a parameter or a member of a C or C++ host's cannot be called: the keywords of
/// C23 and C++23, gcc's macros, and what the header includes. The self-hosted `weir` has the same.
const WORDS: &str = "NULL _Alignas _Alignof _Atomic _BitInt _Bool _Complex _Decimal128 _Decimal32 \
        _Decimal64 _Generic _Imaginary _Noreturn _Static_assert _Thread_local alignas \
        alignof and and_eq asm auto bitand bitor bool break case catch char char16_t \
        char32_t char8_t class co_await co_return co_yield compl concept const const_cast \
        consteval constexpr constinit continue decltype default delete do double \
        dynamic_cast else enum errno explicit export extern false float for friend goto i386 \
        if inline int int16_t int32_t int64_t int8_t int_fast16_t int_fast32_t int_fast64_t \
        int_fast8_t int_least16_t int_least32_t int_least64_t int_least8_t intmax_t intptr_t \
        linux long max_align_t mutable namespace new noexcept not not_eq nullptr nullptr_t \
        offsetof operator or or_eq private protected ptrdiff_t public register \
        reinterpret_cast requires restrict return short signed size_t sizeof static \
        static_assert static_cast struct switch template this thread_local throw true try \
        typedef typeid typename typeof typeof_unqual uint16_t uint32_t uint64_t uint8_t \
        uint_fast16_t uint_fast32_t uint_fast64_t uint_fast8_t uint_least16_t uint_least32_t \
        uint_least64_t uint_least8_t uintmax_t uintptr_t union unix unreachable unsigned \
        using virtual void volatile wchar_t while xor xor_eq";

/// Whether C or C++ has the word `name` itself.
pub fn is_taken(name: &str) -> bool {
    WORDS.split(' ').any(|w| w == name)
}
