//! The Mac architecture, deployment target and SDK travel together on every clang invocation
//! (`Clang::platform`) and in every cached object's key (`Clang::version`).

use std::ffi::OsString;
use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;

/// The oldest macOS the native runtime runs on, (major, minor): the deployment target when
/// `MACOSX_DEPLOYMENT_TARGET` names none, and the oldest it may name.
pub(super) const MIN_MACOS: (u32, u32) = (13, 0);

/// What every compile and link of a macOS build passes, and what identifies it in a cache key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Platform {
    /// `-isysroot <sdk>` and `--target=<arch>-apple-macos<version>`.
    pub flags: Vec<String>,
    /// The flags, then the SDK's `SDKSettings.json` (its version and build): an SDK updated in
    /// place keeps its path.
    pub key: Vec<u8>,
}

/// The build's [`Platform`] from `SDKROOT` (else `xcrun --sdk macosx --show-sdk-path`) and
/// `MACOSX_DEPLOYMENT_TARGET`, asked once per process for each pair; why there is none, as a
/// message naming what to install or set.
pub(super) fn platform() -> Result<Platform, String> {
    type Seen = Vec<((Option<OsString>, Option<OsString>), Platform)>;
    static SEEN: Mutex<Seen> = Mutex::new(Vec::new());
    let env = (
        nonempty(std::env::var_os("SDKROOT")),
        nonempty(std::env::var_os("MACOSX_DEPLOYMENT_TARGET")),
    );
    let mut seen = SEEN.lock().unwrap_or_else(|e| e.into_inner());
    if let Some((_, p)) = seen.iter().find(|(k, _)| *k == env) {
        return Ok(p.clone());
    }
    let target = match &env.1 {
        None => None,
        Some(t) => Some(t.to_str().ok_or_else(|| no_version(&t.to_string_lossy()))?),
    };
    let target = deployment_target(target)?;
    let sdk = sdk(env.0.clone())?;
    let flags = vec![
        "-isysroot".to_string(),
        sdk.display().to_string(),
        // A clang from the other Homebrew prefix can default to a different CPU than Weir.
        format!("--target={}-apple-macos{target}", std::env::consts::ARCH),
    ];
    let mut key = format!("{flags:?}\n").into_bytes();
    // Missing in an SDK clang still links against; the path and the version flag then key it.
    if let Ok(settings) = std::fs::read(sdk.join("SDKSettings.json")) {
        key.extend(settings);
    }
    let p = Platform { flags, key };
    seen.push((env, p.clone()));
    Ok(p)
}

/// The deployment target `MACOSX_DEPLOYMENT_TARGET` names (`major[.minor[.patch]]`), or
/// [`MIN_MACOS`] when it names none; one older than [`MIN_MACOS`] is refused.
fn deployment_target(named: Option<&str>) -> Result<String, String> {
    let (major, minor) = MIN_MACOS;
    let Some(text) = named else {
        return Ok(format!("{major}.{minor}"));
    };
    let mut parts = [0u32; 3];
    for (i, part) in text.split('.').enumerate() {
        if i >= parts.len() || !part.bytes().all(|b| b.is_ascii_digit()) {
            return Err(no_version(text));
        }
        parts[i] = part.parse().map_err(|_| no_version(text))?;
    }
    if (parts[0], parts[1]) < MIN_MACOS {
        return Err(format!(
            "MACOSX_DEPLOYMENT_TARGET={text} is below the minimum macOS version {major}.{minor}"
        ));
    }
    Ok(text.to_string())
}

/// Why `MACOSX_DEPLOYMENT_TARGET`'s `text` is refused when it is no version.
fn no_version(text: &str) -> String {
    format!("MACOSX_DEPLOYMENT_TARGET={text:?} names no macOS version")
}

/// An environment variable's value, an empty one as none (`SDKROOT=` asks `xcrun`).
fn nonempty(v: Option<OsString>) -> Option<OsString> {
    v.filter(|s| !s.is_empty())
}

/// The SDK directory: `sdkroot` (`SDKROOT`), else the one `xcrun` names, its links resolved.
fn sdk(sdkroot: Option<OsString>) -> Result<PathBuf, String> {
    const INSTALL: &str = "install the Command Line Tools (`xcode-select --install`) or set \
                           SDKROOT to a macOS SDK";
    let path = match sdkroot {
        Some(p) => PathBuf::from(p),
        None => {
            let out = Command::new("xcrun")
                .args(["--sdk", "macosx", "--show-sdk-path"])
                .output()
                .map_err(|e| {
                    format!("weir build needs the macOS SDK; `xcrun` failed ({e}); {INSTALL}")
                })?;
            let text = String::from_utf8_lossy(&out.stdout);
            let path = text.trim();
            if !out.status.success() || path.is_empty() {
                return Err(format!(
                    "weir build needs the macOS SDK; `xcrun --sdk macosx --show-sdk-path` found \
                     none ({}): {}; {INSTALL}",
                    out.status,
                    String::from_utf8_lossy(&out.stderr).trim()
                ));
            }
            PathBuf::from(path)
        }
    };
    match std::fs::canonicalize(&path) {
        Ok(p) if p.is_dir() => Ok(p),
        _ => Err(format!(
            "weir build needs the macOS SDK; `{}` is no directory; {INSTALL}",
            path.display()
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::{deployment_target, no_version, nonempty, sdk};
    use std::ffi::OsString;

    /// An empty variable is unset; any other value is kept as written.
    #[test]
    fn an_empty_variable_is_none() {
        assert_eq!(nonempty(Some(OsString::new())), None);
        assert_eq!(nonempty(None), None);
        let p = OsString::from("/sdk");
        assert_eq!(nonempty(Some(p.clone())), Some(p));
    }

    /// A named SDK is that directory with its links resolved; a file or a missing path is
    /// refused, naming it.
    #[test]
    fn a_named_sdk_is_a_directory() {
        let dir = std::env::temp_dir().join(format!("weir-apple-sdk-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("create the SDK directory");
        let file = dir.join("SDKSettings.json");
        std::fs::write(&file, b"{}").expect("write a file");
        let canon = std::fs::canonicalize(&dir).expect("canonicalize");
        assert_eq!(sdk(Some(dir.clone().into_os_string())), Ok(canon));
        for bad in [file, dir.join("missing")] {
            let err = sdk(Some(bad.clone().into_os_string())).expect_err("no SDK");
            assert!(
                err.contains(&format!("`{}` is no directory", bad.display())),
                "{err}"
            );
        }
        std::fs::remove_dir_all(&dir).expect("remove the SDK directory");
    }

    /// No deployment target is the runtime's oldest macOS; a named one is passed as written
    /// from that release on, and refused, naming the variable, when older or no version.
    #[test]
    fn deployment_targets() {
        assert_eq!(deployment_target(None).as_deref(), Ok("13.0"));
        for ok in ["13", "13.0", "13.4.1", "14.5", "26.0", "100"] {
            assert_eq!(deployment_target(Some(ok)).as_deref(), Ok(ok), "{ok}");
        }
        assert_eq!(
            deployment_target(Some("12.7")),
            Err(
                "MACOSX_DEPLOYMENT_TARGET=12.7 is below the minimum macOS version 13.0".to_string()
            )
        );
        assert!(deployment_target(Some("11")).is_err());
        for bad in ["", "13.", ".13", "13.0.0.0", "13.a", "+13", "99999999999"] {
            assert_eq!(deployment_target(Some(bad)), Err(no_version(bad)), "{bad}");
        }
        assert_eq!(
            no_version("x"),
            "MACOSX_DEPLOYMENT_TARGET=\"x\" names no macOS version"
        );
    }
}
