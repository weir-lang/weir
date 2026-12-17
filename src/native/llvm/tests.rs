use super::*;

/// Sub-word fields at sub-word offsets: in a local, a box, a nested struct, an enum payload
/// and a handler's state; vectors and masks aligned to their size, past 8, also in an enum's
/// payload (decision 3873) behind a borrow; declared `align(N)` (systems.md §19) at 64, 128
/// and 4096, below the fields' own, on an empty struct, after a `u8` in a struct and an enum,
/// and on enums (raised as if wrapped, the payload where it was); enums of one variant (no
/// tag) and of payloads aligned below 8 (packed after an alignment member); inline arrays of
/// `u16`, vectors, structs and none, between `u8`s (R-Array).
const SRC: &str = r#"
struct Inner: forget copy { tag: u8, w: u16, v: i32 }
struct Mixed: forget copy { a: i32, b: i32, c: u8, d: u16, e: Bool, n: Inner, z: i64 }
enum Wrap: forget copy { One(Inner, u8), Two(u8, u16) }
struct Holder: forget { k: u16, w: Wrap }
struct Lanes: forget copy { t: u8, v: Simd[4] i32, m: Mask[2] f64, q: Simd[8] u64 }
enum Wide: forget copy { V(u8, Simd[8] i32, u16), W(Simd[16] u8) }
struct HoldWide: forget copy { k: u8, e: Wide }
struct A64: forget copy align(64) { a: u8 }
struct A128: forget copy align(128) { a: u8, v: Simd[4] i32 }
struct A4096: forget copy align(4096) { a: u8, b: i64 }
struct Below: forget copy align(4) { a: u64, b: u8 }
struct Hollow: forget copy align(32) {}
struct HoldAligned: forget copy { k: u8, p: A128, q: u8, r: A4096, s: u16, t: A64, u: Below, h: Hollow }
enum EA: forget copy align(256) { X(u8), Y(Simd[4] i32), Z }
enum EB: forget copy align(4096) { P(u8, A128), Q }
enum EC: forget copy align(8) { R(Simd[8] i32), S(u8) }
struct HoldEnums: forget copy { k: u8, a: EA, b: u16, c: EB, d: u8, e: EC }
enum Solo: forget copy { Only(u8, u16, u64) }
enum Small: forget copy { Sa(u8), Sb(u16, u8, u8, u8), Sc }
enum Odd: forget copy { Oa(Inner, u8), Ob(u32) }
struct HoldSmall: forget copy { k: u8, a: Solo, b: u8, c: Small, d: u8, e: Odd }
struct Arrs: forget copy { k: u8, a: Array[3] u16, b: Array[2] Simd[4] i32, c: u8, e: Array[0] i64, d: Array[2] Inner, f: u8, g: Array[5] u8, h: u16 }
effect Acc { tail op add(x: u16) -> u16; }
handler Sum(tag: u8, mut total: u16) for Acc { tail add(x: u16) { self.total = self.total +% x; self.total } }
fn main[al: Alloc]() -> i64 {
    let m = Mixed { a: 1i32, b: 2i32, c: 3u8, d: 4u16, e: true, n: Inner { tag: 5u8, w: 6u16, v: 7i32 }, z: 100i64 };
    let ar = arena[al]();
    let r = with ar {
        let b = new[ar.alloc] Mixed { a: m.a, b: m.b, c: m.c, d: m.d, e: m.e, n: m.n, z: m.z };
        let h = new[ar.alloc] Holder { k: 9u16, w: if coin() { One(b.n, 11u8) } else { Two(12u8, 13u16) } };
        let x = match &h.w { One(q, t) => from<u8, i64>(q.tag) +% from<u8, i64>(*t), Two(p, q) => from<u16, i64>(*q) };
        let y = from<u8, i64>(b.c) +% x +% from<u16, i64>(h.k);
        destroy b;
        destroy h;
        y
    };
    let s = with acc = Sum(1u8, 2u16) { acc.add(3u16) };
    let l = Lanes { t: 1u8, v: simd_splat<Simd[4] i32>(2i32), m: simd_eq(simd_splat<Simd[2] f64>(1.0), simd_splat<Simd[2] f64>(1.0)), q: simd_splat<Simd[8] u64>(3u64) };
    let v = from<i32, i64>(simd_lane(l.v, 0usize)) +% sat<u64, i64>(mask_bits(l.m)) +% sat<u64, i64>(simd_lane(l.q, 7usize));
    let hw = HoldWide { k: 1u8, e: if coin() { V(2u8, simd_splat<Simd[8] i32>(3i32), 4u16) } else { W(simd_splat<Simd[16] u8>(5u8)) } };
    let wv = match &hw.e { V(a, w, c) => from<i32, i64>(simd_lane(*w, 7usize)) +% from<u16, i64>(*c), W(w) => from<u8, i64>(simd_lane(*w, 15usize)) };
    from<u16, i64>(s) +% r +% from<u8, i64>(l.t) +% v +% wv +% from<u8, i64>(hw.k) +% aligned()
}
fn aligned() -> i64 {
    let h = HoldAligned { k: 1u8, p: A128 { a: 2u8, v: simd_splat<Simd[4] i32>(3i32) }, q: 4u8, r: A4096 { a: 5u8, b: 6i64 }, s: 7u16, t: A64 { a: 8u8 }, u: Below { a: 9u64, b: 10u8 }, h: Hollow {} };
    let e = HoldEnums { k: 1u8, a: if coin() { X(2u8) } else { Y(simd_splat<Simd[4] i32>(3i32)) }, b: 4u16, c: P(5u8, h.p), d: 6u8, e: S(7u8) };
    let x = match &e.a { X(a) => from<u8, i64>(*a), Y(v) => from<i32, i64>(simd_lane(*v, 3usize)), Z => 0i64 };
    let y = match &e.c { P(a, p) => from<u8, i64>(p.a), Q => 0i64 };
    let ar = Arrs { k: 1u8, a: [2u16, 3u16, 4u16], b: array_repeat(simd_splat<Simd[4] i32>(5i32), 2usize), c: 6u8, e: array_repeat(7i64, 0usize), d: [Inner { tag: 8u8, w: 9u16, v: 10i32 }, Inner { tag: 11u8, w: 12u16, v: 13i32 }], f: 14u8, g: [15u8, 16u8, 17u8, 18u8, 19u8], h: 20u16 };
    let hs = HoldSmall { k: 1u8, a: Only(2u8, 3u16, 4u64), b: 5u8, c: if coin() { Sb(6u16, 7u8, 8u8, 9u8) } else { Sc }, d: 10u8, e: Oa(Inner { tag: 11u8, w: 12u16, v: 13i32 }, 14u8) };
    let z = match &hs.c { Sa(a) => from<u8, i64>(*a), Sb(a, b, c, d) => from<u16, i64>(*a) +% from<u8, i64>(*d), Sc => 0i64 };
    let o = match &hs.a { Only(a, b, c) => from<u16, i64>(*b) };
    from<u8, i64>(h.r.a) +% h.r.b +% from<u8, i64>(h.t.a) +% from<u8, i64>(h.u.b) +% x +% y +% from<u8, i64>(e.d) +% from<u8, i64>(ar.c) +% z +% o +% from<u8, i64>(hs.d)
}
"#;

/// Every struct and enum layout the emitter derives alignments from is LLVM's own (each
/// field's offset, each type's size and alignment, as clang folds them), and a field access
/// through an 8-aligned address carries exactly its true alignment: an overstated one is UB
/// the optimiser may exploit.
#[test]
fn layouts_and_field_alignments_are_llvms() {
    let an = crate::Analysis::new("align.w", SRC);
    let idx = an.accepted().expect("checks");
    let (prog, _) =
        crate::native::lower::lower(&idx, an.sources(), "main", false).expect("inside the slice");
    let l = &prog.layouts;
    let id = |name: &str| {
        (l.ids().find(|&i| l[i].name == name)).unwrap_or_else(|| panic!("`{name}` laid out"))
    };
    for name in [
        "Mixed",
        "Inner",
        "Holder",
        "Lanes",
        "HoldWide",
        "A64",
        "A128",
        "A4096",
        "Below",
        "Hollow",
        "HoldAligned",
        "HoldEnums",
        "EA",
        "EB",
        "EC",
        "Solo",
        "Small",
        "Odd",
        "HoldSmall",
        "Arrs",
    ] {
        id(name);
    }
    let e = emitter(&prog, None);
    // Each probe folds to one constant: its expression, and the model's value for it.
    let mut probes: Vec<(String, usize)> = Vec::new();
    let offset = |ty: &str, k: usize| format!("getelementptr ({ty}, ptr null, i32 0, i32 {k})");
    let size = |ty: &str| format!("getelementptr ({ty}, ptr null, i32 1)");
    let align = |ty: &str| format!("getelementptr ({{ i8, {ty} }}, ptr null, i32 0, i32 1)");
    // Each field's offset probe, followed by its type's alignment probe, and the alignment
    // the emitter gives an access to it.
    let mut accesses = Vec::new();
    for s in l.ids() {
        let ty = e.ir(MirTy::Struct(s)).to_string();
        probes.push((size(&ty), l[s].size));
        probes.push((align(&ty), l[s].align));
        match l[s].kind {
            LayoutKind::Struct { .. } => {
                for (k, &fty) in l[s].fields().iter().enumerate() {
                    accesses.push((probes.len(), e.field_align(8, s, k, fty)));
                    probes.push((offset(&ty, k), l[s].offsets()[k]));
                    probes.push((align(&e.ir(fty).to_string()), e.align_of(fty)));
                }
            }
            // `EnumPayload` accesses count their alignment from the payload's offset.
            LayoutKind::Enum { tag, .. } => {
                probes.push((offset(&ty, past_tag(tag)), l[s].payload_offset()))
            }
            // Elements at the element's size apart.
            LayoutKind::Array { elem, .. } => probes.push((
                format!("getelementptr ({ty}, ptr null, i32 0, i32 0, i64 1)"),
                l.type_layout(elem).0,
            )),
            LayoutKind::Pending => panic!("`{}` never laid out", l[s].name),
        }
    }
    // The runtime-owned layouts (`crate::layout`) are the IR types' too.
    for t in [MirTy::Arena, MirTy::Pool] {
        let (ty, (sz, al)) = (e.ir(t).to_string(), l.type_layout(t));
        probes.push((size(&ty), sz));
        probes.push((align(&ty), al));
    }
    // The runtime-owned records are laid out as `Index::layout` states (`crate::layout`).
    use crate::syntax::{Mutability, Ty};
    let view = Ty::byte_view(Mutability::Shared);
    for (ty, s) in [
        (Ty::Mem("r".into()), LayoutId::MEM),
        (view, LayoutId::VIEW),
        (Ty::NewQueue, LayoutId::QUEUE),
        (Ty::NewSlots, LayoutId::SLOTS),
        (Ty::Waker, LayoutId::WAKER),
    ] {
        assert_eq!(idx.layout(&ty), l.type_layout(MirTy::Struct(s)), "`{ty}`");
    }
    // An array is laid out as `Index::layout` states (R-Array).
    use crate::native::mir::LayoutKey;
    use crate::syntax::{IntTy, Len};
    let arrays = [
        (Ty::Fixed(IntTy::U16), MirTy::Fixed(IntTy::U16), 3),
        (Ty::Fixed(IntTy::I64), MirTy::Fixed(IntTy::I64), 0),
        (
            Ty::Named("Inner".into(), None, Vec::new()),
            MirTy::Struct(id("Inner")),
            2,
        ),
    ];
    for (t, m, n) in arrays {
        let ty = Ty::Array(Len::Lit(n), Box::new(t));
        let row = (l.get(&LayoutKey::Array(m, n))).unwrap_or_else(|| panic!("`{ty}` laid out"));
        assert_eq!(idx.layout(&ty), l.type_layout(MirTy::Struct(row)), "`{ty}`");
    }
    let mut ir = emit(
        &prog,
        None,
        None,
        Isa::default(),
        &[],
        false,
        ClaimMode::Stated,
    );
    for (i, (expr, _)) in probes.iter().enumerate() {
        ir!(
            ir,
            "define i64 @weir.probe.{i}() {{\n  ret i64 ptrtoint (ptr {expr} to i64)\n}}"
        );
    }
    // The host's (x86-64) data layout, then AArch64's: `push_align_member` relies on both
    // aligning an `<N x i8>` to `N`.
    let host = crate::native::optimise_llvm(&ir).expect("clang -O2");
    let aarch64 = optimise_for(&ir, "aarch64-unknown-linux-gnu");
    for (target, opt) in [("host", host), ("aarch64", aarch64)] {
        let folded = folded_probes(&opt, probes.len());
        for ((expr, model), llvm) in probes.iter().zip(&folded) {
            assert_eq!(Some(*model), *llvm, "{target}: {expr}");
        }
    }
    // The declared alignments themselves, as `Index::layout` states them (systems.md §19).
    for (name, want) in [
        ("A64", (64, 64)),
        ("A128", (128, 128)),
        ("A4096", (4096, 4096)),
        ("Below", (16, 8)),
        ("Hollow", (32, 32)),
        ("HoldAligned", (12288, 4096)),
        ("EA", (256, 256)),
        ("EB", (4096, 4096)),
        ("EC", (64, 32)),
    ] {
        let got = l.type_layout(MirTy::Struct(id(name)));
        assert_eq!(got, want, "`{name}`'s (size, align)");
    }
    assert_eq!(
        l[id("EA")].payload_offset(),
        16,
        "`EA`'s payload, as if wrapped"
    );
    assert_eq!(
        l[id("EB")].payload_offset(),
        128,
        "`EB`'s payload, as if wrapped"
    );
    for (i, access) in accesses {
        let truth = offset_align(probes[i].1).min(8).min(probes[i + 1].1);
        assert_eq!(access, truth, "{}", probes[i].0);
    }
}

/// `ir` optimised by `clang -O2` for `target`, whose data layout it takes.
fn optimise_for(ir: &str, target: &str) -> String {
    let dir = std::env::temp_dir().join(format!("weir-layout-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let (src, out) = (dir.join("in.ll"), dir.join("out.ll"));
    std::fs::write(&src, ir).expect("writes the IR");
    let st = std::process::Command::new(crate::native::clang())
        .args(["-O2", "-S", "-emit-llvm", "-Wno-override-module"])
        .arg(format!("--target={target}"))
        .arg(&src)
        .arg("-o")
        .arg(&out)
        .status()
        .expect("runs clang");
    assert!(st.success(), "clang --target={target}: {st}");
    let opt = std::fs::read_to_string(&out).expect("reads the optimised IR");
    let _ = std::fs::remove_dir_all(&dir);
    opt
}

/// The constant each `@weir.probe.<i>` of optimised `opt` returns, for `n` probes.
fn folded_probes(opt: &str, n: usize) -> Vec<Option<usize>> {
    let mut folded = vec![None; n];
    let mut lines = opt.lines();
    while let Some(line) = lines.next() {
        let Some((_, rest)) = line.split_once("@weir.probe.") else {
            continue;
        };
        let Some((i, _)) = rest
            .split_once("()")
            .filter(|_| line.starts_with("define "))
        else {
            continue;
        };
        let ret = lines.next().and_then(|l| l.trim().strip_prefix("ret i64 "));
        folded[i.parse::<usize>().expect("a probe index")] =
            ret.map(|v| v.parse::<usize>().expect("a folded constant"));
    }
    folded
}
