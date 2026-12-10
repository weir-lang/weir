#!/bin/sh
# A stand-in compiler for tests/native/toolchain.rs: `--version` prints $FAKE_CLANG_VERSION as
# clang's first line, and any other call fails, naming itself on stderr.
if [ "$#" != 1 ] || [ "$1" != --version ]; then
    echo "fake clang asked to compile" >&2
    exit 1
fi
printf '%s\nTarget: x86_64-pc-linux-gnu\nThread model: posix\n' "$FAKE_CLANG_VERSION"
