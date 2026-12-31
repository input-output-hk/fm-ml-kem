#!/usr/bin/env bash
# The caller supplies the pinned tools and a writable libcrux source tree.
set -euo pipefail

charon=$1
aeneas=$2
work=$3

# Keep artifacts built with --sysroot=default separate from Miri builds.
export CARGO_TARGET_DIR="$work/target"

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
    "$charon" cargo --preset=aeneas --sysroot=default --include libcrux_secrets \
        --opaque libcrux_secrets::zeroization --dest-file "$work/portable.llbc" \
        "${roots[@]}" -- --locked --lib --no-default-features \
        --features mlkem512,mlkem768,mlkem1024
)
"$aeneas" -backend lean -use-lean-modules false -sequential "$work/portable.llbc" -dest "$work" -namespace MLKEM.Models.Libcrux
python3 extraction/adapt.py "$work/Portable.lean" "$work/Adapted.lean"
mv "$work/Adapted.lean" MLKEM/Models/Libcrux/Portable.lean
