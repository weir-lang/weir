//! What a Darwin host answers, as Weir's values name it: Linux's errno numbers and Linux's
//! `makedev` encoding of a device. Compiled on every host so its tests run on Linux too; only a
//! Darwin host calls it (`files::errno`, `meta::host_stat`).

use super::{EIO, EOPNOTSUPP};

/// The Linux errno of Darwin's errno `n` (Darwin's and Linux's `errno.h`): 1 to 34 are the
/// same but `EDEADLK`, 11, which is Linux's `EAGAIN`; elsewhere the Linux errno of the same
/// name; `ENOTSUP` and `EOPNOTSUPP` both Linux's 95, `EPROCLIM` `EAGAIN` (Linux's answer at a
/// process limit), `ENOATTR` `ENODATA` (Linux's for a missing extended attribute), `EQFULL`
/// `ENOBUFS`, `EAUTH` and `ENEEDAUTH` `EACCES`, Mach-O's four `ENOEXEC`; `EIO` for an errno
/// Linux has no counterpart of (the RPC ones, `EFTYPE`, `EPWROFF`, `EDEVERR`, `ENOPOLICY`,
/// `ENOTCAPABLE`) and for any other number. rt.c maps the same table at its results.
pub(super) fn errno(n: i32) -> i64 {
    match n {
        11 => 35,               // EDEADLK
        1..=34 => i64::from(n), // the same numbers
        35 => 11,               // EAGAIN
        36 => 115,              // EINPROGRESS
        37 => 114,              // EALREADY
        38 => 88,               // ENOTSOCK
        39 => 89,               // EDESTADDRREQ
        40 => 90,               // EMSGSIZE
        41 => 91,               // EPROTOTYPE
        42 => 92,               // ENOPROTOOPT
        43 => 93,               // EPROTONOSUPPORT
        44 => 94,               // ESOCKTNOSUPPORT
        45 | 102 => EOPNOTSUPP, // ENOTSUP, EOPNOTSUPP
        46 => 96,               // EPFNOSUPPORT
        47 => 97,               // EAFNOSUPPORT
        48 => 98,               // EADDRINUSE
        49 => 99,               // EADDRNOTAVAIL
        50 => 100,              // ENETDOWN
        51 => 101,              // ENETUNREACH
        52 => 102,              // ENETRESET
        53 => 103,              // ECONNABORTED
        54 => 104,              // ECONNRESET
        55 | 106 => 105,        // ENOBUFS, EQFULL
        56 => 106,              // EISCONN
        57 => 107,              // ENOTCONN
        58 => 108,              // ESHUTDOWN
        59 => 109,              // ETOOMANYREFS
        60 => 110,              // ETIMEDOUT
        61 => 111,              // ECONNREFUSED
        62 => 40,               // ELOOP
        63 => 36,               // ENAMETOOLONG
        64 => 112,              // EHOSTDOWN
        65 => 113,              // EHOSTUNREACH
        66 => 39,               // ENOTEMPTY
        67 => 11,               // EPROCLIM
        68 => 87,               // EUSERS
        69 => 122,              // EDQUOT
        70 => 116,              // ESTALE
        71 => 66,               // EREMOTE
        77 => 37,               // ENOLCK
        78 => 38,               // ENOSYS
        80 | 81 => 13,          // EAUTH, ENEEDAUTH
        84 => 75,               // EOVERFLOW
        85..=88 => 8,           // EBADEXEC, EBADARCH, ESHLIBVERS, EBADMACHO
        89 => 125,              // ECANCELED
        90 => 43,               // EIDRM
        91 => 42,               // ENOMSG
        92 => 84,               // EILSEQ
        93 | 96 => 61,          // ENOATTR, ENODATA
        94 => 74,               // EBADMSG
        95 => 72,               // EMULTIHOP
        97 => 67,               // ENOLINK
        98 => 63,               // ENOSR
        99 => 60,               // ENOSTR
        100 => 71,              // EPROTO
        101 => 62,              // ETIME
        104 => 131,             // ENOTRECOVERABLE
        105 => 130,             // EOWNERDEAD
        _ => EIO,
    }
}

/// Darwin's device number `d` (its `dev_t`, an 8-bit major in the top byte and a 24-bit minor,
/// widened by `MetadataExt`, sign and all) in Linux's `makedev` encoding of the same major and
/// minor, which `Metadata::dev` and `rdev` answer (std/fs.weir).
#[cfg(any(unix, test))]
pub(super) fn dev(d: u64) -> u64 {
    let d = d as u32;
    let (major, minor) = (u64::from(d >> 24), u64::from(d & 0x00ff_ffff));
    (major << 8) | ((minor & !0xff) << 12) | (minor & 0xff)
}

#[cfg(test)]
mod tests {
    use super::{dev, errno};

    /// Darwin's `sys/errno.h` past the 34 numbers Linux shares, `EDEADLK` (11) included.
    const DARWIN: [(&str, i32); 74] = [
        ("EDEADLK", 11),
        ("EAGAIN", 35),
        ("EINPROGRESS", 36),
        ("EALREADY", 37),
        ("ENOTSOCK", 38),
        ("EDESTADDRREQ", 39),
        ("EMSGSIZE", 40),
        ("EPROTOTYPE", 41),
        ("ENOPROTOOPT", 42),
        ("EPROTONOSUPPORT", 43),
        ("ESOCKTNOSUPPORT", 44),
        ("ENOTSUP", 45),
        ("EPFNOSUPPORT", 46),
        ("EAFNOSUPPORT", 47),
        ("EADDRINUSE", 48),
        ("EADDRNOTAVAIL", 49),
        ("ENETDOWN", 50),
        ("ENETUNREACH", 51),
        ("ENETRESET", 52),
        ("ECONNABORTED", 53),
        ("ECONNRESET", 54),
        ("ENOBUFS", 55),
        ("EISCONN", 56),
        ("ENOTCONN", 57),
        ("ESHUTDOWN", 58),
        ("ETOOMANYREFS", 59),
        ("ETIMEDOUT", 60),
        ("ECONNREFUSED", 61),
        ("ELOOP", 62),
        ("ENAMETOOLONG", 63),
        ("EHOSTDOWN", 64),
        ("EHOSTUNREACH", 65),
        ("ENOTEMPTY", 66),
        ("EPROCLIM", 67),
        ("EUSERS", 68),
        ("EDQUOT", 69),
        ("ESTALE", 70),
        ("EREMOTE", 71),
        ("EBADRPC", 72),
        ("ERPCMISMATCH", 73),
        ("EPROGUNAVAIL", 74),
        ("EPROGMISMATCH", 75),
        ("EPROCUNAVAIL", 76),
        ("ENOLCK", 77),
        ("ENOSYS", 78),
        ("EFTYPE", 79),
        ("EAUTH", 80),
        ("ENEEDAUTH", 81),
        ("EPWROFF", 82),
        ("EDEVERR", 83),
        ("EOVERFLOW", 84),
        ("EBADEXEC", 85),
        ("EBADARCH", 86),
        ("ESHLIBVERS", 87),
        ("EBADMACHO", 88),
        ("ECANCELED", 89),
        ("EIDRM", 90),
        ("ENOMSG", 91),
        ("EILSEQ", 92),
        ("ENOATTR", 93),
        ("EBADMSG", 94),
        ("EMULTIHOP", 95),
        ("ENODATA", 96),
        ("ENOLINK", 97),
        ("ENOSR", 98),
        ("ENOSTR", 99),
        ("EPROTO", 100),
        ("ETIME", 101),
        ("EOPNOTSUPP", 102),
        ("ENOPOLICY", 103),
        ("ENOTRECOVERABLE", 104),
        ("EOWNERDEAD", 105),
        ("EQFULL", 106),
        ("ENOTCAPABLE", 107),
    ];

    /// rt.c's `weir_errno` as (Darwin name, Linux number): its `ERRNO_RENUMBERED` pairs and the
    /// cases of its `switch`, a run of `case` labels sharing the `return` that ends it.
    fn runtime_table() -> Vec<(String, i64)> {
        let rt = include_str!("../../native/rt.c");
        let from = rt
            .find("#define ERRNO_RENUMBERED")
            .expect("ERRNO_RENUMBERED");
        let to = from
            + rt[from..]
                .find("default: return EIO;")
                .expect("weir_errno's default");
        let body = &rt[from..to];
        let mut table = Vec::new();
        let pairs = &body[..body.find("static int64_t weir_errno").expect("weir_errno")];
        for f in pairs.split("F(").skip(1) {
            let (name, rest) = f.split_once(',').expect("F(name, linux)");
            let linux = rest[..rest.find(')').expect(")")].trim();
            table.push((name.trim().to_string(), linux.parse().expect("a number")));
        }
        let cases = &body[body.find("#undef ERRNO_TO_LINUX").expect("#undef")..];
        let mut labels = Vec::new();
        for line in cases.lines().map(str::trim) {
            let Some(case) = line.strip_prefix("case ") else {
                continue;
            };
            let (name, ret) = case.split_once(':').expect("case NAME:");
            labels.push(name.trim().to_string());
            if let Some(n) = ret.trim().strip_prefix("return ") {
                let n: i64 = n.trim_end_matches(';').parse().expect("a number");
                table.extend(labels.drain(..).map(|l| (l, n)));
            }
        }
        assert!(labels.is_empty(), "case labels with no return: {labels:?}");
        table
    }

    /// Each Darwin errno rt.c renumbers is the Linux errno it names, here as there (the native
    /// and the interpreted host answer alike); every other Darwin number past 34 is `EIO`, and
    /// below 35 the numbers agree but `EDEADLK`'s.
    #[test]
    fn darwin_errnos_are_the_runtime_s_linux_numbers() {
        let darwin = |name: &str| DARWIN.iter().find(|(n, _)| *n == name).map(|(_, d)| *d);
        let table = runtime_table();
        assert!(table.len() > 50, "{table:?}");
        let mut mapped = Vec::new();
        for (name, linux) in &table {
            let d = darwin(name).unwrap_or_else(|| panic!("{name} is no Darwin errno"));
            assert_eq!(errno(d), *linux, "Darwin {name} ({d})");
            mapped.push(d);
        }
        for d in 35..=110 {
            if !mapped.contains(&d) {
                assert_eq!(errno(d), 5, "Darwin errno {d}");
            }
        }
        assert!((1..=34).all(|n| n == 11 || errno(n) == i64::from(n)));
    }

    /// A Darwin errno no Linux errno names is `EIO`, never the Linux errno its number happens
    /// to be (Darwin's `EFTYPE`, 79, is Linux's `ELIBACC`; its `EBADRPC`, 72, `EMULTIHOP`).
    #[test]
    fn darwin_errnos_without_a_linux_name_are_eio() {
        for n in [72, 73, 74, 75, 76, 79, 82, 83, 103, 107, 108, 0, -1] {
            assert_eq!(errno(n), 5, "Darwin errno {n}");
        }
    }

    /// Darwin's `makedev(1, 4)` (0x0100_0004) is Linux's 0x104; a minor past a byte and a
    /// `dev_t` that `MetadataExt` sign-extended keep their major and minor.
    #[test]
    fn darwin_devices_take_linux_makedev() {
        assert_eq!(dev(0x0100_0004), 0x104);
        assert_eq!(dev(0x2d12_3456), (0x12_3400 << 12) | (0x2d << 8) | 0x56);
        assert_eq!(dev(-1i64 as u64), (0xff_ff00 << 12) | (0xff << 8) | 0xff);
    }
}
