//! Over-aligned types (systems.md §19): `align(N)`, `N` from 1 to 256, on struct and enum
//! declarations, below or above their fields' alignment. `aligned_items` puts it on the
//! declarations a program already makes (the shared `DECLS` and each production's own), so
//! their values sit at other offsets, strides and alignments in locals, handler state, boxes,
//! arenas, pools, `Buf`s and frames. `align_stmt` declares a struct of small fields at some
//! alignment, nested after a `u8` in a struct and in an enum payload, and stores each in
//! locals, `Buf`s, boxes and raw slots of the root heap, an arena and a pool; the values read
//! back, their `layout_of` and their slots' `ptr_align_offset` make the outcome depend on the
//! layout, so a native layout that differs from `Index::layout` shows in the differential.
//! Core W only: Kernel W has no `align` (`weir kernel` exits 2), and `kernel.rs` never writes
//! one.

use super::*;

/// The inner struct's fields: declaration, literal (with `{k}` for an `Int` its `a` wraps)
/// and natural alignment. `a: u8` is the field read back.
const FIELDS: &[(&str, &str, u64)] = &[
    ("a: u8", "a: wrap<Int, u8>({k})", 1),
    ("a: u8, w: u64", "a: wrap<Int, u8>({k}), w: 7u64", 8),
    ("w: u32, a: u8", "w: 5u32, a: wrap<Int, u8>({k})", 4),
    ("h: u16, a: u8", "h: 3u16, a: wrap<Int, u8>({k})", 2),
];

/// The largest `N` drawn is `1 << (EXPS - 1)`: 256, past an arena's chunk alignment cap (128).
const EXPS: usize = 9;

/// One family of types: `Ai` (small fields, maybe aligned), `Ao` (a `u8`, then an `Ai`, then
/// an `Int`) and `Ae` (variants `X(u8, Ai)`, `Y(Int)`, `Z`), with constructors `mk*` and
/// readers `rd*` taking a borrow.
#[derive(Clone)]
pub(super) struct ASet {
    i: String,
    o: String,
    e: String,
    x: String,
    y: String,
    z: String,
    /// The `FIELDS` row of `Ai`.
    fields: usize,
    /// The alignment of `Ai`, `Ao` and `Ae`, as `Index::layout` computes it.
    eff: [u64; 3],
}

impl ASet {
    fn name(&self, which: usize) -> &str {
        [&self.i, &self.o, &self.e][which]
    }

    /// A literal of `Ai` whose `a` wraps `k`.
    fn lit_i(&self, k: &str) -> String {
        format!(
            "{} {{ {} }}",
            self.i,
            FIELDS[self.fields].1.replace("{k}", k)
        )
    }

    /// A literal of `Ao` from `k`.
    fn lit_o(&self, k: &str) -> String {
        format!("{} {{ t: 1u8, s: {}, k: {k} }}", self.o, self.lit_i(k))
    }
}

impl<S: Source> Gen<S> {
    /// ` align(N)` with probability `p`, else nothing.
    fn align_attr(&mut self, p: f64) -> (String, u64) {
        if self.chance(p) {
            let n = 1u64 << self.rng.below(EXPS);
            (format!(" align({n})"), n)
        } else {
            (String::new(), 1)
        }
    }

    /// `text` (declarations, one or more per line) with ` align(N)` after the destruction kind
    /// of each struct and enum header, each with probability `p`.
    pub(super) fn aligned_items(&mut self, text: &str, p: f64) -> String {
        let mut out = String::with_capacity(text.len());
        for line in text.split_inclusive('\n') {
            match header_kind_end(line) {
                Some(at) if self.chance(p) => {
                    let (attr, _) = self.align_attr(1.0);
                    out.push_str(&line[..at]);
                    out.push_str(&attr);
                    out.push_str(&line[at..]);
                }
                _ => out.push_str(line),
            }
        }
        out
    }

    /// A family of aligned types: the last one declared, or a fresh one.
    fn aset(&mut self) -> ASet {
        if !self.asets.is_empty() && self.chance(0.7) {
            return self.asets[self.asets.len() - 1].clone();
        }
        let [i, o, e] = ["Ai", "Ao", "Ae"].map(|p| self.fresh(p));
        let [x, y, z] = ["AX", "AY", "AZ"].map(|p| self.fresh(p));
        let fields = self.rng.below(FIELDS.len());
        let (ai, ni) = self.align_attr(0.85);
        let (ao, no) = self.align_attr(0.5);
        let (ae, ne) = self.align_attr(0.5);
        let eff_i = FIELDS[fields].2.max(ni);
        let eff = [eff_i, eff_i.max(8).max(no), eff_i.max(8).max(ne)];
        self.items.push(format!(
            "struct {i}: forget copy{ai} {{ {} }}\n\
             struct {o}: forget copy{ao} {{ t: u8, s: {i}, k: Int }}\n\
             enum {e}: forget copy{ae} {{ {x}(u8, {i}), {y}(Int), {z} }}\n\
             fn rd_{i}(s: &{i}) -> Int {{ from<u8, Int>(s.a) }}\n\
             fn rd_{o}(o: &{o}) -> Int {{ from<u8, Int>(o.t) +% from<u8, Int>(o.s.a) +% o.k }}\n\
             fn rd_{e}(e: &{e}) -> Int {{ match &*e {{ {x}(t, s) => from<u8, Int>(*t) +% from<u8, Int>(s.a), {y}(n) => *n, {z} => 0 }} }}",
            FIELDS[fields].0
        ));
        let s = ASet {
            i,
            o,
            e,
            x,
            y,
            z,
            fields,
            eff,
        };
        self.items.push(format!(
            "fn mk_{}(k: Int) -> {} {{ {} }}\nfn mk_{}(k: Int) -> {} {{ {} }}\nfn mk_{}(k: Int) -> {} {{ {}(wrap<Int, u8>(k), {}) }}",
            s.i,
            s.i,
            s.lit_i("k"),
            s.o,
            s.o,
            s.lit_o("k"),
            s.e,
            s.e,
            s.x,
            s.lit_i("k +% 1")
        ));
        self.asets.push(s.clone());
        s
    }

    /// An `Alloc` to run a helper under: a model arena's (its owner, entered by `with` around
    /// the call; none where `hole_arena` has no `Alloc` to declare one over) or a visible
    /// `Alloc` capability's.
    fn align_alloc(&mut self, out: &mut Vec<String>) -> Option<(Option<String>, String)> {
        if self.chance(0.5)
            && let Some((_, a, _)) = self.hole_arena(out)
        {
            let al = format!("{a}.alloc");
            return Some((Some(a), al));
        }
        Some((None, self.cap(CapK::Alloc)?))
    }

    /// `call` under `owner` (entered by `with`), guarded, bound to a fresh `Int` named `p`#.
    fn align_call(&mut self, out: &mut Vec<String>, p: &str, owner: Option<String>, call: String) {
        let g = self.guard();
        let code = match owner {
            Some(a) => format!("with {a} {{ {call} }}{g}"),
            None => format!("{call}{g}"),
        };
        self.bind_int(out, p, code);
    }

    /// Statements over a family of aligned types; see the module comment.
    pub(super) fn align_stmt(&mut self, out: &mut Vec<String>) {
        let s = self.aset();
        let v = self.simple_int().code;
        match self.rng.below(5) {
            0 => {
                // Nested after a `u8`, in a local, read through a borrow.
                let l = self.fresh("ao");
                out.push(format!("let {l} = {};", s.lit_o(&v)));
                self.bind_int(out, "ar", format!("rd_{}(&{l})", s.o));
            }
            1 => {
                // In an enum payload after a `u8`.
                let l = self.fresh("ae");
                let init = match self.rng.below(4) {
                    0 => s.z.clone(),
                    1 => format!("{}({v})", s.y),
                    _ => format!("{}(2u8, {})", s.x, s.lit_i(&v)),
                };
                out.push(format!("let {l} = {init};"));
                self.bind_int(out, "ar", format!("rd_{}(&{l})", s.e));
            }
            2 => {
                let code: Vec<String> = [&s.i, &s.o, &s.e]
                    .iter()
                    .map(|t| format!("layout_of<{t}>().size *% 4usize +% layout_of<{t}>().align"))
                    .collect();
                self.bind_int(
                    out,
                    "al",
                    format!("unsafe {{ wrap<usize, Int>({}) }}", code.join(" +% ")),
                );
            }
            3 => self.align_buf(out, &s, &v),
            _ => self.align_raw(out, &s, &v),
        }
    }

    /// A `Buf` of one of the family's types: each element's offset from its alignment (0) and
    /// its value read back through a pointer.
    fn align_buf(&mut self, out: &mut Vec<String>, s: &ASet, v: &str) {
        let Some(p) = self.cap(CapK::Panic) else {
            return;
        };
        let Some((owner, al)) = self.align_alloc(out) else {
            return;
        };
        let w = self.rng.below(3);
        let (t, eff) = (s.name(w).to_string(), s.eff[w]);
        let n = 1 + self.rng.below(5);
        let f = self.fresh("abuf");
        self.items.push(format!(
            "fn {f}[c: Alloc, p: Panic](k: Int) -> Int {{\n    \
             let v = buf_with_capacity<{t}>[c](1usize);\n    \
             for i in 0..{n} {{ buf_push<{t}>[c](&mut v, mk_{t}(k +% i)) }};\n    \
             let s = buf_slice_checked<{t}>[p](&v, 0usize, {n}usize);\n    \
             let q = slice_ptr(s);\n    \
             let acc = 0;\n    \
             for i in 0..{n} {{\n        \
             let e = ptr_offset(q, wrap<Int, usize>(i));\n        \
             acc = acc +% wrap<usize, Int>(ptr_align_offset(e, {eff}usize)) *% 1000 +% unsafe {{ rd_{t}(ptr_ref(e)) }}\n    \
             }};\n    \
             destroy[c] v;\n    \
             acc\n}}"
        ));
        self.align_call(out, "ab", owner, format!("{f}[{al}, {p}]({v})"));
    }

    /// Raw slots of the family's struct types after a 3-byte allocation, and a box: the slots'
    /// offsets from their alignment (0) and every value read back; in the root heap, a model
    /// arena or a fresh pool.
    fn align_raw(&mut self, out: &mut Vec<String>, s: &ASet, v: &str) {
        let Some((owner, al)) = self.align_alloc(out) else {
            return;
        };
        let w = self.rng.below(2);
        let (t, eff) = (s.name(w).to_string(), s.eff[w]);
        let lit = if w == 0 { s.lit_i("k") } else { s.lit_o("k") };
        let f = self.fresh("araw");
        self.items.push(format!(
            "fn {f}[c: Alloc](k: Int) -> Int {{\n    \
             let x = alloc_raw<u8>[c](3usize);\n    \
             let p = alloc_raw<{t}>[c](2usize);\n    \
             let q = ptr_offset(p, 1usize);\n    \
             let o = wrap<usize, Int>(ptr_align_offset(p, {eff}usize) +% ptr_align_offset(q, {eff}usize)) *% 1000;\n    \
             unsafe {{ ptr_write(p, mk_{t}(k)); ptr_write(q, mk_{t}(k +% 1)) }};\n    \
             let r = unsafe {{ rd_{t}(ptr_ref(p)) +% rd_{t}(ptr_ref(q)) }};\n    \
             unsafe {{ free_raw[c](p, 2usize); free_raw[c](x, 3usize) }};\n    \
             let b = new[c] {lit};\n    \
             let bv = rd_{t}(&*b);\n    \
             destroy b;\n    \
             o +% r +% bv\n}}"
        ));
        let call = if self.chance(0.3) {
            let pf = self.fresh("apool");
            self.items.push(format!(
                "fn {pf}[al: Alloc](k: Int) -> Int {{ let pl = pool[al](); let r = with pl {{ {f}[pl.alloc](k) }}; destroy pl; r }}"
            ));
            format!("{pf}[{al}]({v})")
        } else {
            format!("{f}[{al}]({v})")
        };
        self.align_call(out, "aw", owner, call);
    }
}

/// Where ` align(N)` goes in `line` if it starts a struct or enum declaration: just after its
/// destruction kind (the last `: forget`/`: destruct`/`: linear` before the `{`, past any
/// bounds of its type parameters).
fn header_kind_end(line: &str) -> Option<usize> {
    let body = line
        .strip_prefix("struct ")
        .or_else(|| line.strip_prefix("enum "))?;
    let start = line.len() - body.len();
    let head = &line[..line.find('{').unwrap_or(line.len())];
    if head.contains(" align(") {
        return None;
    }
    [": forget", ": destruct", ": linear"]
        .iter()
        .filter_map(|k| head.rfind(k).map(|i| i + k.len()))
        .filter(|&end| end > start && (end == head.len() || head[end..].starts_with([' ', '{'])))
        .max()
}
