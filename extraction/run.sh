#!/usr/bin/env bash
# Run from the repository root with Rustup's cargo and the pinned tools available.
set -euo pipefail

root=$(pwd)
aeneas_dir=$(realpath "${AENEAS_DIR:-../aeneas}")
charon_dir="$aeneas_dir/charon"
aeneas="$aeneas_dir/src/_build/default/main.exe"
charon="$charon_dir/bin/charon"
work="$root/.work"
mkdir -p "$work"

check_revision() {
    local dir=$1
    local rev=$2
    if [[ $(git -C "$dir" rev-parse HEAD) != "$rev" ]] ||
       ! git -C "$dir" diff --quiet HEAD --; then
        echo "Expected a clean checkout of $rev in $dir" >&2
        exit 1
    fi
}
check_revision "$aeneas_dir" e70d34ee2348bcac07f69e6ae5b0c874781d2965
check_revision "$charon_dir" bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9
check_revision libcrux 5669b5db513996f66559c02ce943b7c7873f1fb2
bash extraction/generate.sh "$charon" "$aeneas" "$work"
