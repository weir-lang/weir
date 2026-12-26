#!/bin/sh
# Prints the `weir` that a recipe runs: $WEIR where it is set; with WEIR_BY=self the one written in Weir,
# which `just bootstrap` makes (target/selfhost/weir); else this tree's release build, made first.
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
if [ -n "${WEIR:-}" ]; then
    weir=$WEIR
elif [ "${WEIR_BY:-rust}" = self ]; then
    weir=$root/target/selfhost/weir
else
    (cd "$root" && RUSTC_WRAPPER='' CARGO_INCREMENTAL=0 cargo build --release --quiet) >&2
    weir=${CARGO_TARGET_DIR:-$root/target}/release/weir
fi
[ -x "$weir" ] || { echo "no $weir: \`just bootstrap\` makes target/selfhost/weir" >&2; exit 2; }
echo "$weir"
