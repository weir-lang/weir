#!/bin/sh
# scripts/release.sh <weir> [<directory>]: the release's archives for Linux, x86-64 and aarch64, made
# from this commit by an earlier `weir` alone (scripts/seed.sh), in <directory> (target/release-weir):
# weir-<version>-<machine>-linux.tar.gz, each `weir` and the licences, and SHA256SUMS of the archives and
# of what is in them. The same commit gives the same bytes: `weir` does whichever `weir` it is made from,
# and an archive has the commit's time and no owner. GNU tar and gzip write it.
set -eu
[ $# -ge 1 ] || { echo "usage: scripts/release.sh <weir> [<directory>]" >&2; exit 2; }
from=$(cd "$(dirname "$1")" && pwd)/$(basename "$1")
cd "$(dirname "$0")/.."
out=${2:-target/release-weir}
rm -rf "$out"
mkdir -p "$out"
out=$(cd "$out" && pwd)
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "release: the tree has changes" >&2; exit 1; }
WEIR_COMMIT=$(git rev-parse --short=12 HEAD)
export WEIR_COMMIT
at=$(git log -1 --format=%ct)

SEED_KEEP=1 scripts/seed.sh "$from" "$out/seed"
weir2=$out/seed/work/weir2
machine() { # machine <name> <program>
    name=weir-$version-$1-linux
    mkdir "$out/$name"
    WEIR_ROOT=$PWD "$weir2" pack "$2" "$out/$name/weir"
    cp README.md CHANGELOG.md LICENSE-MIT LICENSE-APACHE "$out/$name/"
    chmod 644 "$out/$name"/*.md "$out/$name"/LICENSE-*
    tar --format=ustar --sort=name --mtime="@$at" --owner=0 --group=0 --numeric-owner -C "$out" -cf - "$name" \
        | gzip -9n >"$out/$name.tar.gz"
    names="$names $name.tar.gz $name/weir"
}
names=
version=$("$out/seed/weir" --version | cut -d' ' -f2)
WEIR_ROOT=$PWD WEIR_BACKEND=own "$weir2" build --unchecked -O --target aarch64-linux selfhost/weir.weir -o "$out/seed/arm" 2>/dev/null
machine x86_64 "$weir2"
machine aarch64 "$out/seed/arm"
(cd "$out" && sha256sum $names >SHA256SUMS && cat SHA256SUMS)
rm -rf "$out/seed"
