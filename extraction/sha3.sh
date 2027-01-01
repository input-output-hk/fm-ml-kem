#!/usr/bin/env bash
# Called by generate.sh after checking Cargo.lock.
set -euo pipefail

charon=$1
aeneas=$2
work=$3
mkdir -p "$work/sha3"
roots=()
for op in sha256 sha512 shake256 incremental::shake128_init incremental::shake128_absorb_final incremental::shake128_squeeze_first_three_blocks incremental::shake128_squeeze_next_block; do
    roots+=(--start-from "crate::portable::$op")
done
(
    cd libcrux/crates/algorithms/sha3
    "$charon" cargo --preset=aeneas --sysroot=default --mir optimized \
        --dest-file "$work/sha3/sha3.llbc" \
        "${roots[@]}" -- --locked --release --lib --no-default-features
)
# The pinned tool reports the two unreachable debug closures. Reject
# any other error, any missing output, or an incomplete retained body.
out=$(mktemp -d "$work/sha3/run.XXXXXXXX")
status=0
"$aeneas" -backend lean -use-lean-modules false -sequential "$work/sha3/sha3.llbc" -dest "$out" -namespace MLKEM.Models.Libcrux.SHA3 \
    > "$out/aeneas.log" 2>&1 || status=$?
if [[ "$status" != 1 ]] || ! grep -Fq 'because of 2 errors, including 1 unique errors' "$out/aeneas.log"; then
    cat "$out/aeneas.log" >&2
    exit 1
fi
python3 extraction/adapt_sha3.py "$out/Sha3.lean" "$out/Adapted.lean"
mv "$out/Adapted.lean" MLKEM/Models/Libcrux/Sha3.lean
echo "Portable SHA-3 release extraction from $out/Sha3.lean"
