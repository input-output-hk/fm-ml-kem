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
check_revision "$aeneas_dir" 74a460a2f80ecea481bbdf1a08f881633c3bb097
check_revision "$charon_dir" a1d989057b50b0429ccd96c5b4c4428b9b218b21
check_revision libcrux 5669b5db513996f66559c02ce943b7c7873f1fb2
if [[ ! -e libcrux/Cargo.lock ]]; then
    cp extraction/Cargo.lock libcrux/Cargo.lock
fi
cmp extraction/Cargo.lock libcrux/Cargo.lock

bash extraction/sha3.sh "$charon" "$aeneas" "$work"

roots=()
for size in 512 768 1024; do
    for op in generate_key_pair encapsulate decapsulate validate_public_key validate_private_key; do
        roots+=(--start-from "crate::mlkem${size}::portable::$op")
    done
done
(
    cd libcrux/libcrux-ml-kem
    "$charon" cargo --preset=aeneas --include libcrux_secrets \
        --opaque libcrux_secrets::zeroization --dest-file "$work/portable.llbc" \
        "${roots[@]}" -- --locked --lib --no-default-features \
        --features mlkem512,mlkem768,mlkem1024
)
"$aeneas" -backend lean "$work/portable.llbc" -dest "$work" -namespace MLKEM.Models.Libcrux
python3 extraction/adapt.py "$work/Portable.lean" "$work/Adapted.lean"
mv "$work/Adapted.lean" MLKEM/Models/Libcrux/Portable.lean
