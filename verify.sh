#!/usr/bin/env bash
# Run from the directory containing lakefile.toml with Lean 4.37.0 on Linux.
set -euo pipefail
export LEAN_NUM_THREADS=1
out=${1:-.lake/replay}
mkdir -p "$out"
proof=$out/question_1_11.ndjson

lake build
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
import Steklov
import Lean
open Lean

#check Steklov.counterexample
#print axioms Steklov.question_1_11
#print axioms Steklov.witness
#print axioms Steklov.connected_pairing
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``Steklov.question_1_11, ``Steklov.witness, ``Steklov.connected_pairing] do
    let info ← getConstInfo n
    unless info.isTheorem do throwError "Expected a theorem: {n}"
    let constants := info.type.getUsedConstants
    for c in constants do
      let some i := env.getModuleIdxFor? c | throwError "Unknown constant: {c}"
      let mod := env.header.moduleNames[i.toNat]!
      if (`Steklov).isPrefixOf mod then throwError "{n} type uses {c} from {mod}"
    IO.println s!"{n}: {constants.size} type constants, none from Steklov"
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom: {a}"
LEAN

lake env leanchecker -v Steklov
lake env leanexport Steklov -- Steklov.question_1_11 Steklov.witness Steklov.connected_pairing > "$proof"
sha256sum "$proof"
lake env leanchecker --from-export "$proof"
lake env leanchecker-paranoid --from-export "$proof"
lake env lean4lean --import "$proof"
jq -n --arg path "$proof" '{
  export_file_path: $path, num_threads: 1, stack_size_bytes: 134217728,
  permitted_axioms: ["propext", "Classical.choice", "Quot.sound"],
  unpermitted_axiom_hard_error: true, nat_extension: true, string_extension: true,
  pp_to_stdout: true, print_success_message: true
}' > "$out/nanoda.json"
lake env nanoda_bin "$out/nanoda.json"
lake env con-ron --verified --jobs=1 "$proof"
lake env con-leche --verified --jobs=1 "$proof"
lake env leanchecker --fresh -v Steklov
