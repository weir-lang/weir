# Security policy

## Supported versions

The latest 0.x release only. Weir is at 0.x and keeps no maintenance branches: a fix lands on `master` and ships in the next release.

## What is a security issue

Report these privately:

- **Memory unsafety or undefined behaviour in a native binary** (`weir build`) built from a program the checker accepts and that has no `unsafe` block or `extern` declaration of its own. A program's own `unsafe` code carries its own obligations; unsafety reached from safe code through the standard library is covered.
- **Package handling**: `weir fetch` and whatever reads `weir.pkg`, `weir.lock` and fetched dependencies. Checking or building a package must not run anything a dependency wrote, write outside the package and the dependency cache, or accept a dependency whose files do not match the hash `weir.lock` pins.
- **The language server on an untrusted workspace**: opening a workspace in an editor that runs `weir lsp` must not execute code from it, or read or write files outside it and weir's own cache.

## What is not

A program the checker accepts on which one of the interpreter's run-time monitors fires (`weir run` or `weir explore` ends in `violation[<monitor>]`) is a soundness hole. It is the bug this project most wants to hear about, and it is reported in public: open a "Soundness hole" issue ([template](.github/ISSUE_TEMPLATE/soundness.yml); [CONTRIBUTING.md](CONTRIBUTING.md) "The soundness challenge" says what counts). If the same program also makes a native binary memory-unsafe, report that privately, as above.

A crash of `weir` itself on a file you gave it (`weir: internal error at …`) and a wrong or unhelpful diagnostic are ordinary bugs.

## How to report

Through GitHub's private vulnerability reporting: [open a draft security advisory](https://github.com/weir-lang/weir/security/advisories/new) (the repository's "Security" tab, "Report a vulnerability"). Include the program or package, the output of `weir --version` and `clang --version`, the Linux kernel (`uname -r`), and the commands that show the problem.

One maintainer reads these reports, with no response time promised. A confirmed issue is fixed on `master`, released, and credited in [CHANGELOG.md](CHANGELOG.md) unless you ask otherwise.
