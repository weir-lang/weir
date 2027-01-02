//! Partition the emitter's location-free IR, not arbitrary LLVM input. A function has one
//! definition; importing it for inlining must never create a second function address.

use std::collections::HashMap;
use std::path::PathBuf;

use super::*;
use crate::sha256::Sha256;

// Below two units the extra clang processes buy little. Keep the partition independent of
// how many CPUs a build happens to have, including a build of a previously cached program.
const UNIT_BYTES: usize = 1024 * 1024;
const MAX_UNITS: usize = 16;

pub(super) fn splittable(opts: BuildOpts<'_>) -> bool {
    opts.opt.optimising()
        && opts.debug == DebugInfo::None
        && opts.remarks == Remarks::Off
        && opts.sanitizer.is_none()
        && opts.library.is_none()
}

pub(super) fn eligible(ir: &str, opts: BuildOpts<'_>) -> bool {
    splittable(opts) && ir.len() >= 2 * UNIT_BYTES
}

struct Function<'a> {
    name: &'a str,
    signature: &'a str,
    body: &'a str,
    import: bool,
    callees: Vec<usize>,
    home: usize,
    exported: bool,
}

struct Module<'a> {
    common: String,
    /// The program's storage with a C name, which one unit defines.
    named: Vec<&'a str>,
    constants: Vec<(&'a str, Cow<'a, str>)>,
    functions: Vec<Function<'a>>,
}

/// The emitter spells global identifiers unquoted. A quoted byte string is not a reference.
fn globals(text: &str) -> impl Iterator<Item = &str> {
    text.split('"').step_by(2).flat_map(|code| {
        code.split('@').skip(1).map(|tail| {
            let n = tail
                .bytes()
                .take_while(|b| b.is_ascii_alphanumeric() || b"_.$-".contains(b))
                .count();
            &tail[..n]
        })
    })
}

impl<'a> Module<'a> {
    fn partition(mut ir: &'a str, count: usize) -> Self {
        let mut common = String::new();
        let mut named = Vec::new();
        let mut constants = Vec::new();
        let mut functions = Vec::new();
        while !ir.is_empty() {
            let (line, rest) = ir.split_once('\n').unwrap_or((ir, ""));
            ir = rest;
            if let Some(head) = line.strip_prefix("define ") {
                let name = globals(head).next().expect("a function name");
                let end = ir.find("\n}").expect("a function end") + 2;
                let body = &ir[..end];
                ir = &ir[end..];
                // The inline thread-local accessors are local to every module.
                if name.starts_with("weir.") {
                    let _ = writeln!(common, "{line}\n{body}");
                    continue;
                }
                let signature = head.strip_suffix(" {").expect("an emitted definition");
                functions.push(Function {
                    name,
                    signature,
                    body,
                    // An export is C's by its name, so one unit alone defines it.
                    import: signature.starts_with("internal ")
                        && (signature.ends_with(" alwaysinline")
                            || signature.ends_with(" inlinehint")
                            || (body.len() <= 16 * 1024 && !signature.ends_with(" noinline"))),
                    callees: Vec::new(),
                    home: 0,
                    exported: false,
                });
            } else if line.starts_with("@.") {
                // Only unnamed_addr constants: the emitter interns every relocation target
                // before its containing data, so selection needs one backwards pass.
                let name = globals(line).next().expect("a constant name");
                // A borrow of a constant has one address in every unit (W-Const clause 9).
                let line = match name.starts_with(".data.") || name.starts_with(".bytes.") {
                    true => Cow::Owned(line.replacen("private", "linkonce_odr hidden", 1)),
                    false => Cow::Borrowed(line),
                };
                constants.push((name, line));
            } else if line.contains(" zeroinitializer, align ") && !line.contains(" = internal ") {
                named.push(line);
            } else if line.contains(" = internal ") {
                // A `static`, and unlike their accessors the two cells of inner_note, are one
                // for all units, even when a drive and its step land in different ones.
                let _ = writeln!(
                    common,
                    "{}",
                    line.replacen("internal", "linkonce_odr hidden", 1)
                );
            } else if !line.is_empty() {
                let _ = writeln!(common, "{line}");
            }
        }
        let index: HashMap<_, _> = functions
            .iter()
            .enumerate()
            .map(|(i, f)| (f.name, i))
            .collect();
        for f in &mut functions {
            f.callees = globals(f.body)
                .filter_map(|n| index.get(n).copied())
                .collect();
        }
        // Lowering emits callees next to the first caller that instantiated them. Cut that
        // postorder in chunks so LLVM still sees single-use helpers as single-use.
        let mut bytes = 0;
        let target = functions
            .iter()
            .map(|f| f.body.len())
            .sum::<usize>()
            .div_ceil(count)
            .max(1);
        let mut loads = vec![0; count];
        let mut uses = vec![0usize; functions.len()];
        for f in &mut functions {
            f.home = bytes / target;
            loads[f.home] += f.body.len();
            bytes += f.body.len();
            for &callee in &f.callees {
                uses[callee] += 1;
            }
        }
        // An imported copy misses LLVM's last-use inlining bonus. Prefer moving a single-use
        // helper to its caller; still offer the body for import when the unit is full.
        for i in (0..functions.len()).rev() {
            let home = functions[i].home;
            for k in 0..functions[i].callees.len() {
                let j = functions[i].callees[k];
                let f = &mut functions[j];
                if uses[j] == 1
                    && f.home != home
                    && !f.signature.ends_with(" noinline")
                    && loads[home] + f.body.len() <= target + target / 3
                {
                    loads[f.home] -= f.body.len();
                    loads[home] += f.body.len();
                    f.home = home;
                }
            }
        }
        Self {
            common,
            named,
            constants,
            functions,
        }
    }

    fn units(mut self, count: usize) -> Vec<String> {
        #[derive(Clone, Copy, PartialEq)]
        enum Use {
            Absent,
            Declare,
            Define,
        }
        let mut plans = Vec::new();
        for home in 0..count {
            let mut plan = vec![Use::Absent; self.functions.len()];
            let mut todo = Vec::new();
            for (i, f) in self.functions.iter().enumerate() {
                if f.home == home {
                    plan[i] = Use::Define;
                    todo.push(i);
                }
            }
            if todo.is_empty() {
                continue;
            }
            while let Some(i) = todo.pop() {
                for &j in &self.functions[i].callees {
                    if plan[j] != Use::Absent {
                        continue;
                    }
                    plan[j] = if self.functions[j].import {
                        todo.push(j);
                        Use::Define
                    } else {
                        Use::Declare
                    };
                }
            }
            for (f, u) in self.functions.iter_mut().zip(&plan) {
                f.exported |= f.home != home && *u != Use::Absent;
            }
            plans.push((home, plan));
        }
        let mut units = Vec::with_capacity(plans.len());
        for (home, plan) in plans {
            let mut text = self.common.clone();
            for line in &self.named {
                let _ = match units.is_empty() {
                    true => writeln!(text, "{line}"),
                    false => {
                        let decl = line.replacen(" = ", " = external ", 1);
                        writeln!(text, "{}", decl.replacen(" zeroinitializer", "", 1))
                    }
                };
            }
            for (f, u) in self.functions.iter().zip(plan) {
                if u == Use::Absent {
                    continue;
                }
                let Some(sig) = f.signature.strip_prefix("internal ") else {
                    let _ = match f.home == home {
                        true => writeln!(text, "define {} {{\n{}", f.signature, f.body),
                        false => writeln!(text, "declare {}", f.signature),
                    };
                    continue;
                };
                if !f.exported {
                    let _ = writeln!(text, "define {} {{\n{}", f.signature, f.body);
                    continue;
                }
                if u == Use::Declare {
                    let _ = writeln!(text, "declare hidden {sig}");
                } else {
                    let import = if f.home == home {
                        ""
                    } else {
                        "available_externally "
                    };
                    let _ = writeln!(text, "define {import}hidden {sig} {{\n{}", f.body);
                }
            }
            let mut used: std::collections::HashSet<_> =
                globals(&text).filter(|s| s.starts_with('.')).collect();
            let mut data = Vec::new();
            for (name, line) in self.constants.iter().rev() {
                if used.contains(name) {
                    used.extend(globals(line).skip(1));
                    data.push(line);
                }
            }
            for line in data.into_iter().rev() {
                let _ = writeln!(text, "{line}");
            }
            units.push(text);
        }
        units
    }
}

struct Object {
    path: PathBuf,
    source: ObjectSource,
}

// Never let a cache hit suppress a compiler warning.
enum ObjectSource {
    Cached(String),
    Scratch(Scratch, String),
}

fn object(
    clang: &Clang,
    flags: &[Cow<'_, str>],
    dir: &Path,
    ir: &str,
) -> Result<Object, BuildError> {
    let mut digest = Sha256::default();
    for part in [clang.cmd.as_bytes(), &clang.version]
        .into_iter()
        .chain(flags.iter().map(|f| f.as_bytes()))
        .chain([ir.as_bytes()])
    {
        digest.update(&(part.len() as u64).to_le_bytes());
        digest.update(part);
    }
    let key = digest.hex();
    if let Some(path) = cache::cached(dir, "cgu", &key) {
        return Ok(Object {
            path,
            source: ObjectSource::Cached(key),
        });
    }
    let tmp = Scratch::new(dir, "build")?;
    let input = tmp.write("prog.ll", ir.as_bytes())?;
    let output = tmp.path().join("prog.o");
    let mut cmd = Command::new(&clang.cmd);
    cmd.args(flags.iter().map(|f| f.as_ref()))
        .arg("-c")
        .arg(input)
        .arg("-o")
        .arg(&output);
    let out = run_clang(&clang.cmd, &mut cmd)?;
    if !out.stderr.is_empty() {
        return Ok(Object {
            path: output,
            source: ObjectSource::Scratch(tmp, String::from_utf8_lossy(&out.stderr).into_owned()),
        });
    }
    let path = cache::store(dir, &tmp, "cgu", &key, &output)?;
    Ok(Object {
        path,
        source: ObjectSource::Cached(key),
    })
}

/// Reopen and verify each referenced object; never reuse an executable or a link result.
pub(super) fn relink(
    clang: &Clang,
    keys: &[u8],
    out: &Path,
    opts: BuildOpts<'_>,
) -> Result<Option<String>, BuildError> {
    let tmp = Scratch::in_temp("build")?;
    let dir = cache::cache_dir(tmp.owner())?;
    let mut cmd = Command::new(&clang.cmd);
    cmd.args(flags(clang, opts).iter().map(|f| f.as_ref()));
    let (units, []) = keys.as_chunks::<64>() else {
        return Ok(None);
    };
    // Partitioning skips empty homes; moving helpers can leave a single populated unit.
    if !(1..=MAX_UNITS).contains(&units.len()) {
        return Ok(None);
    }
    for unit in units {
        let Some(key) = std::str::from_utf8(unit)
            .ok()
            .filter(|s| s.bytes().all(|b| b.is_ascii_hexdigit()))
        else {
            return Ok(None);
        };
        let Some(path) = cache::cached(&dir, "cgu", key) else {
            return Ok(None);
        };
        cmd.arg(path);
    }
    cmd.args(runtime_objects(clang, opts, tmp.owner())?);
    link(&clang.cmd, &mut cmd, opts, out).map(Some)
}

#[expect(
    clippy::disallowed_methods,
    reason = "native builds run on a Linux or macOS host, never the playground's engine"
)]
pub(super) fn compile(
    clang: &Clang,
    ir: &str,
    out: &Path,
    opts: BuildOpts<'_>,
) -> Result<(String, Option<Vec<u8>>), BuildError> {
    let tmp = Scratch::in_temp("build")?;
    let dir = cache::cache_dir(tmp.owner())?;
    let link_flags = flags(clang, opts);
    let mut compile_flags = link_flags.clone();
    compile_flags.extend(super::LOOPS.map(Into::into));
    let count = (ir.len() / UNIT_BYTES).min(MAX_UNITS);
    let units = Module::partition(ir, count).units(count);
    let mut results: Vec<_> = units.iter().map(|_| None).collect();
    let queue = Mutex::new(units.into_iter().zip(&mut results));
    let work = || loop {
        let job = queue.lock().expect("unit queue").next();
        let Some((unit, result)) = job else { break };
        *result = Some(object(clang, &compile_flags, &dir, &unit));
    };
    let jobs = std::thread::available_parallelism().map_or(1, usize::from);
    let rt = std::thread::scope(|s| {
        for _ in 1..jobs.min(count) {
            if std::thread::Builder::new().spawn_scoped(s, work).is_err() {
                break;
            }
        }
        let rt = runtime_objects(clang, opts, tmp.owner());
        work();
        rt
    })?;
    let mut cmd = Command::new(&clang.cmd);
    cmd.args(link_flags.iter().map(|f| f.as_ref()));
    let mut stderr = String::new();
    let mut scratch = Vec::new();
    let mut keys = Vec::with_capacity(results.len() * 64);
    for r in results {
        let obj = r.expect("every unit compiled")?;
        cmd.arg(obj.path);
        match obj.source {
            ObjectSource::Cached(key) => keys.extend_from_slice(key.as_bytes()),
            ObjectSource::Scratch(tmp, warning) => {
                scratch.push(tmp);
                stderr.push_str(&warning);
            }
        }
    }
    cmd.args(rt);
    stderr.push_str(&link(&clang.cmd, &mut cmd, opts, out)?);
    Ok((stderr, scratch.is_empty().then_some(keys)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `@w.<name>`, its body `size` bytes as `partition` measures it, calling `callees` in order.
    fn def(name: &str, attrs: &str, callees: &[&str], size: usize) -> String {
        let calls: String = (callees.iter())
            .map(|c| format!("  call void @w.{c}()\n"))
            .collect();
        let body = format!("{calls}  ret void\n;");
        let pad = " ".repeat(size - body.len() - "\n}".len());
        format!("define internal void @w.{name}(){attrs} {{\n{body}{pad}\n}}\n")
    }

    /// Each unit's definitions and declarations, by their first lines.
    fn heads(ir: &str, count: usize) -> Vec<Vec<String>> {
        (Module::partition(ir, count).units(count).iter())
            .map(|u| {
                (u.lines())
                    .filter(|l| l.starts_with("define ") || l.starts_with("declare "))
                    .map(str::to_string)
                    .collect()
            })
            .collect()
    }

    /// A borrow of a constant is one address in every unit (W-Const clause 9): each unit that
    /// uses its global defines it under the one name the linker keeps. A string's own global,
    /// whose address nothing reads, stays the unit's.
    #[test]
    fn units_share_the_globals_borrows_name() {
        let ir = [
            "@.str.0 = private unnamed_addr constant [1 x i8] c\"a\"\n".to_string(),
            "@.data.0 = private unnamed_addr constant <{ ptr }> <{ ptr @.str.0 }>, align 8\n"
                .into(),
            def("a", "", &[], 400).replacen("  ret void", "  ;@.data.0\n  ret void", 1),
            def("b", "", &[], 400).replacen("  ret void", "  ;@.data.0\n  ret void", 1),
        ]
        .concat();
        let units = Module::partition(&ir, 2).units(2);
        assert_eq!(units.len(), 2);
        for u in units {
            assert!(
                u.contains("@.data.0 = linkonce_odr hidden unnamed_addr constant")
                    && u.contains("@.str.0 = private unnamed_addr constant"),
                "{u}"
            );
        }
    }

    #[test]
    fn single_use_helpers_follow_their_callers_while_the_unit_has_room() {
        // 1,600 bytes in two units of 800: d and e start in the second.
        let ir = [
            def("a", "", &[], 400),
            def("b", "", &["a"], 300),
            def("c", "", &["d", "e"], 300),
            def("d", "", &["b"], 300),
            def("e", "", &[], 300),
        ]
        .concat();
        // d takes b, leaving c the room to take d; e no longer fits beside them; a follows b.
        assert_eq!(
            heads(&ir, 2),
            [
                vec![
                    "define available_externally hidden void @w.a() {",
                    "define available_externally hidden void @w.b() {",
                    "define internal void @w.c() {",
                    "define internal void @w.d() {",
                    "define available_externally hidden void @w.e() {",
                ],
                vec![
                    "define hidden void @w.a() {",
                    "define hidden void @w.b() {",
                    "define hidden void @w.e() {",
                ],
            ]
        );
    }

    #[test]
    fn a_unit_imports_small_and_hinted_callees_and_declares_the_rest() {
        let ir = [
            def("small", "", &[], 2_000),
            def("kept", " noinline", &[], 2_000),
            def("always", " alwaysinline", &[], 20_000),
            def("hinted", " inlinehint", &[], 20_000),
            def("large", "", &[], 20_000),
            // Each callee called twice, so none moves to this unit.
            def(
                "user",
                "",
                &[
                    "small", "small", "kept", "kept", "always", "always", "hinted", "hinted",
                    "large", "large",
                ],
                40_000,
            ),
        ]
        .concat();
        assert_eq!(
            heads(&ir, 2),
            [
                vec![
                    "define hidden void @w.small() {",
                    "define hidden void @w.kept() noinline {",
                    "define hidden void @w.always() alwaysinline {",
                    "define hidden void @w.hinted() inlinehint {",
                    "define hidden void @w.large() {",
                ],
                vec![
                    "define available_externally hidden void @w.small() {",
                    "declare hidden void @w.kept() noinline",
                    "define available_externally hidden void @w.always() alwaysinline {",
                    "define available_externally hidden void @w.hinted() inlinehint {",
                    "declare hidden void @w.large()",
                    "define internal void @w.user() {",
                ],
            ]
        );
    }
}
