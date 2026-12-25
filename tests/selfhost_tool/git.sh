# Makes a repository `git/lib` and a package `git/app` that depends on its commit.
set -e
mkdir -p git/lib git/app
printf 'package lib\n' > git/lib/weir.pkg
printf 'pub fn three() -> Int {\n    3\n}\n' > git/lib/three.weir
grep -v '^pub' pkg/area.iface > git/lib/three.iface
printf 'pub fn three__lib__three() -> Int\n' >> git/lib/three.iface
git -C git/lib -c init.defaultBranch=main init --quiet
git -C git/lib add .
git -C git/lib commit --quiet -m lib
rev=$(git -C git/lib rev-parse HEAD)
printf 'package app\ndep lib git file://%s/git/lib rev %s\n' "$PWD" "$rev" > git/app/weir.pkg
printf 'use lib::three::{three};\n\nfn main() -> Int {\n    three()\n}\n' > git/app/main.weir
