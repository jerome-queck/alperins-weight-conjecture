/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Copyright (c) 2026 AWC contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from LeanChecker.lean by Kim Morrison and Sebastian Ullrich.
-/
import Lean.CoreM
import Lean.Replay

open Lean

private def sums := #[`Finset.sum, `Multiset.sum, `Multiset.foldr, `List.foldr]

/-- Let empty sums reduce before comparing their summands. These remain definitions. -/
private def prioritize (c : ConstantInfo) : ConstantInfo :=
  match c with
  | .defnInfo d => if sums.contains d.name then .defnInfo { d with hints := .opaque } else c
  | _ => c

private def validate (orig : Environment) (fresh : Kernel.Environment) : IO Unit := do
  let mut total := 0
  let mut proofs := 0
  for (n, c) in orig.constants.map₁ do
    if c.isUnsafe || c.isPartial then continue
    let some verified := fresh.find? n | throw <| IO.userError s!"Missing {n}"
    unless verified == prioritize c && Expr.equal verified.type c.type do
      throw <| IO.userError s!"Unexpected change to {n}"
    if let some v := c.value? true then
      unless (verified.value? true).any (Expr.equal v) do
        throw <| IO.userError s!"Changed value of {n}"
    total := total + 1
    if c.isTheorem then proofs := proofs + 1
  IO.println s!"Matched {total} safe, total declarations including {proofs} theorem bodies."

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let orig ← importModules #[{ module := `AWC }] {}
  for n in #[`AWC.blockwise_alperin_weight_character_sum,
             `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber] do
    let some (.thmInfo _) := orig.find? n | throw <| IO.userError s!"Expected theorem {n}"
  for n in sums do
    let some (.defnInfo d) := orig.find? n | throw <| IO.userError s!"Expected definition {n}"
    let .regular h := d.hints | throw <| IO.userError s!"Unexpected hint for {n}"
    IO.println s!"Unfolding priority of {n} from regular {h} to opaque"
  let imported := orig.constants.map₁.foldl (fun m n c => m.insert n (prioritize c))
    ({} : Std.HashMap Name ConstantInfo)
  IO.println s!"Replaying AWC and its imports ({orig.header.moduleNames.size} modules)"
  (← IO.getStdout).flush
  let fresh ← (← mkEmptyEnvironment).toKernelEnv.replay imported
  validate orig fresh
