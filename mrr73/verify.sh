#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:?pass built AWC lean folder}" && pwd)
cd "$base"
test -f .lake/build/lib/lean/Block/Theorem.olean
export LEAN_NUM_THREADS=1 LEAN_ABORT_ON_PANIC=1 RUST_MIN_STACK=67108864
export PATH="$(lean --print-prefix)/bin:$PATH"
lean --version
mkdir "${2:?pass new output directory}"
tmp=$(cd "$2" && pwd)
cp "$src"/*.lean "$tmp/"
export LEAN_PATH="$tmp:$base/.lake/build/lib/lean"
for p in "$base"/.lake/packages/*; do LEAN_PATH="$LEAN_PATH:$p/.lake/build/lib/lean"; done
for m in Cyclic{Local,Action,Conj,Selection,Bridge,Induction,Extension,Card,Orbit,Double,Mass,Inertia,Counting,Central,Restrict,Marks,Descent,Equivariance,Theorem,Outer} MRR{Ext,Local,Fixed,Count,Theorem,Characters,Defect}; do
  echo "Checking $m"
  nice -n 12 lean -j1 --trust=0 -DwarningAsError=true -R "$tmp" -o "$tmp/$m.olean" "$tmp/$m.lean"
done
nice -n 12 python3 -B "$src/replay.py" "$tmp"
