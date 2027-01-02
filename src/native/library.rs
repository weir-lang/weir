//! `weir build --lib` (systems.md §29): the program's exports as a library for a C host. Both kinds
//! are position-independent and show their exports alone, so the runtime each carries is its own
//! and several go into one host.

use std::path::Path;
use std::process::Command;

use super::{BuildError, BuildOpts, Clang, Library, LibraryKind, link, run_clang};
use crate::cache::{Scratch, io_err};

/// Whether this host's `weir` makes libraries: Mach-O names its exports and its hooks another way.
pub const SUPPORTED: bool = cfg!(target_os = "linux");
pub const UNSUPPORTED: &str = "`--lib` makes libraries for Linux alone";

/// What the runtime is compiled with for a library besides `flags`.
pub(super) const RUNTIME_FLAGS: [&str; 2] = ["-fvisibility=hidden", "-DWEIR_RT_LIBRARY"];

/// Links `cmd`, which compiles the program and names the runtime's objects, into the library at
/// `out`, whose symbols are `exports`; `tmp` holds what is between.
pub(super) fn make(
    clang: &Clang,
    mut cmd: Command,
    opts: BuildOpts<'_>,
    lib: Library<'_>,
    exports: &[String],
    tmp: &Scratch,
    out: &Path,
) -> Result<String, BuildError> {
    match lib.kind {
        LibraryKind::Shared => shared(clang, cmd, opts, exports, tmp, out),
        LibraryKind::Static => {
            // One object, so that the exports alone are left to clash with another library's; what
            // they do not reach is left out here, since a host's own link may not.
            let joined = tmp.path().join("joined.o");
            cmd.args(["-r", "-nostdlib", "-fuse-ld=bfd", "-Wl,--gc-sections"])
                .args(exports.iter().map(|e| format!("-Wl,-u,{e}")))
                .arg("-o")
                .arg(&joined);
            let log = run_clang(&clang.cmd, &mut cmd)?;
            let mut keep = tool(clang, "objcopy")?;
            keep.args((exports.iter()).map(|e| format!("--keep-global-symbol={e}")))
                .arg(&joined);
            run_tool(&mut keep)?;
            let archive = tmp.path().join("lib.a");
            run_tool(tool(clang, "ar")?.arg("rcsD").arg(&archive).arg(&joined))?;
            std::fs::copy(&archive, out).map_err(|e| io_err("cannot write", out, e))?;
            Ok(String::from_utf8_lossy(&log.stderr).into_owned())
        }
    }
}

fn shared(
    clang: &Clang,
    mut cmd: Command,
    opts: BuildOpts<'_>,
    exports: &[String],
    tmp: &Scratch,
    out: &Path,
) -> Result<String, BuildError> {
    // A version script holds back what a `--link-lib` archive brings too.
    let globals: String = exports.iter().map(|e| format!("{e}; ")).collect();
    let script = tmp.write(
        "exports.map",
        format!("{{ global: {globals}local: *; }};\n").as_bytes(),
    )?;
    let mut version = std::ffi::OsString::from("-Wl,--version-script=");
    version.push(&script);
    // The name a host built against the file asks the loader for.
    let mut soname = std::ffi::OsString::from("-Wl,-soname,");
    soname.push(out.file_name().unwrap_or(out.as_os_str()));
    cmd.arg("-shared").arg(version).arg(soname).args([
        // Inside the library its exports are its own, whatever the host defines.
        "-Wl,-Bsymbolic-functions",
        // `dlclose` leaves it mapped: a thread that ends later still runs its destructor of the
        // runtime's caches, and the host may hold its `Str`s.
        "-Wl,-z,nodelete",
    ]);
    if opts.sanitizer.is_none() {
        // A symbol nothing defines fails here and not at the host's first call. A sanitizer's are
        // the host's executable's.
        cmd.arg("-Wl,-z,defs");
    }
    link(&clang.cmd, &mut cmd, opts, out)
}

/// The binutils program `name` this clang would run.
fn tool(clang: &Clang, name: &str) -> Result<Command, BuildError> {
    let mut ask = Command::new(&clang.cmd);
    let found = run_clang(&clang.cmd, ask.arg(format!("-print-prog-name={name}")))?.stdout;
    Ok(Command::new(String::from_utf8_lossy(&found).trim_end()))
}

fn run_tool(cmd: &mut Command) -> Result<(), BuildError> {
    let name = cmd.get_program().to_string_lossy().into_owned();
    let output = cmd.output().map_err(|e| {
        BuildError::CompileFailed(format!(
            "a static library needs GNU binutils: cannot run `{name}`: {e}"
        ))
    })?;
    match output.status.success() {
        true => Ok(()),
        false => Err(BuildError::CompileFailed(format!(
            "`{name}` failed ({}):\n{}",
            output.status,
            String::from_utf8_lossy(&output.stderr)
        ))),
    }
}
