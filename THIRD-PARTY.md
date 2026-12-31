# Third-party code and dependencies

The `weir` binary has no dependencies: `Cargo.toml` has no `[dependencies]` section, and nothing third-party is vendored in the tree but the Unicode Character Database files std's tables are generated from (tests/unicode/ucd/). This file lists the code ported from other projects and what the tests, benches and playground use from outside. Designs taken from other systems are marked `[from X]` where they appear in the docs and in comments; those are ideas, not code.

## Ported code, shipped in the binary

- **rapidhash** in `std/cmp.weir` (`Hasher`). The hasher is a port to Weir of the in-memory hasher of the [rapidhash](https://github.com/hoxxep/rapidhash) Rust crate, licensed MIT or Apache-2.0 (Copyright (c) 2024 Liam Gray), itself an implementation of Nicolas De Carli's [rapidhash](https://github.com/Nicoshev/rapidhash), licensed MIT. Weir is licensed MIT or Apache-2.0 too ([LICENSE-MIT](LICENSE-MIT), [LICENSE-APACHE](LICENSE-APACHE)).
- **FreeBSD msun and musl's math** in `std/math.weir` (the float functions). Each is a port to Weir of the C function as the Rust [`libm`](https://github.com/rust-lang/compiler-builtins/tree/master/libm) crate 0.2.16 (MIT) carries it, which is [musl](https://musl.libc.org)'s `src/math` (for `exp`, `exp2`, `log`, `log2` and `pow`, as musl had them before 1.1.20 took ARM's table-driven ones). The fdlibm-lineage functions (`exp`, `log`, `log2`, `log10`, `log1p`, `expm1`, `pow`, `sin`, `cos`, `tan`, their argument reduction, `asin`, `acos`, `atan`, `atan2`, `cbrt`) are Copyright (C) 1993–2004 Sun Microsystems, Inc., under the notice "Permission to use, copy, modify, and distribute this software is freely granted, provided that this notice is preserved."; `exp2` (s_exp2.c) is Copyright (c) 2005 David Schultz, under the two-clause BSD licence; musl's own `sinh`, `cosh`, `tanh`, `asinh`, `acosh`, `atanh`, `hypot` and `__expo2` are Copyright © 2005–2020 Rich Felker, et al., under the MIT licence.
- **Schubfach** in `std/bytes.weir` (`shortest_decimal`). It follows Alexander Bolz's [`schubfach.cc`](https://github.com/abolz/Drachennest) (Boost Software License 1.0, Copyright 2020 Alexander Bolz), an implementation of Raffaello Giulietti's algorithm, over the table of powers this module has for reading floats.
- **unicode-width** in `std/width.weir`. Its width rules are a port to Weir of the [unicode-width](https://github.com/unicode-rs/unicode-width) Rust crate 0.2.3 (`src/lookup.rs`, `src/width_info.rs`, and the derivation in its `scripts/unicode.py`, which tests/unicode/ucd.rs follows), licensed MIT or Apache-2.0 (Copyright The Rust Project Developers).
- **regex-syntax**'s Unicode class resolution in `std/ucd.weir` (`class`, `class_by_value`, the UAX #44 LM3 name matching, `SimpleCaseFolder`'s orbit and overlap queries) follows the [regex-syntax](https://github.com/rust-lang/regex) Rust crate 0.8.12's `src/unicode.rs`, licensed MIT or Apache-2.0 (Copyright The Rust Project Developers).
- **The Unicode Character Database** 18.0.0: the tables of `std/unicode.weir`, `std/debug.weir`, `std/ucd.weir` and `std/width.weir` are derived from its files, kept (comments stripped, as tests/unicode/ucd/README.md says) in `tests/unicode/ucd/` with the Unicode License v3 beside them ([LICENSE-UNICODE](tests/unicode/ucd/LICENSE-UNICODE)), Copyright © 1991-2026 Unicode, Inc.

## Used by the tests, not shipped

- **hegeltest** 0.49.2 (MIT), the one dev-dependency: property-based testing for the program generator and the law tests. `Cargo.lock` pins it and what it pulls in: hegeltest-macros (MIT), parking_lot, parking_lot_core, lock_api, scopeguard, smallvec, libc, cfg-if, bitflags, proc-macro2, quote, syn, windows-link (each MIT or Apache-2.0), redox_syscall (MIT) and unicode-ident ((MIT or Apache-2.0) and Unicode-3.0). `cargo metadata` prints the list.
- **clang** (LLVM, Apache-2.0 with LLVM exceptions) is run by `weir build` as an installed program; none of it is in the tree or linked into `weir`.

## Used by the benches, not vendored

The comparison programs under `bench/` are written for this repository and fetch or link their dependencies when built:

- **tokio** (MIT) and what it pulls in, for `bench/http/tokio` (its `Cargo.toml` and `Cargo.lock` name them).
- **liburing** (LGPL-2.1 or MIT), linked by `bench/http/uring/server.c` from the system's installation.
- The Rust twins in `bench/iter/rust` and `bench/kernels/rust` use the Rust standard library only.
- The load generator **oha** (MIT) and **hyperfine** (MIT or Apache-2.0) are installed programs the bench scripts run.

## Site and playground

`playground/web/` holds no third-party JavaScript or CSS: every script and stylesheet there is written for this repository, and its pages load nothing from another origin.

- **IBM Plex Sans** and **IBM Plex Mono** (SIL Open Font License 1.1, Copyright © 2017 IBM Corp. with Reserved Font Name "Plex"), in `playground/web/fonts/` with their licence (`LICENSE.txt`): eight WOFF2 files exactly as IBM ships them in the npm packages `@ibm/plex-sans` 1.1.0 and `@ibm/plex-mono` 2.5.0 (`fonts/split/woff2/`: the Latin 1 and Pi ranges), unmodified, so they keep their name. The site's pages use them (`fonts.css`); the `weir` binary embeds none of them, and a `weir doc` page names the family and falls back to the system's fonts.
