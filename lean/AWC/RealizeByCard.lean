-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SheetBounds
public import Mathlib.Data.FunLike.Fintype

/-! # Maximal homomorphism counts imply the universal property -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {r : ℕ}

theorem tail_prod {a b : Fin (r+1) → G} (ha : (List.ofFn a).prod = 1)
    (hb : (List.ofFn b).prod = 1) (ht : (fun i : Fin r => a i.succ) = fun i => b i.succ) :
    a = b := by
  rw [List.ofFn_succ,List.prod_cons,ht] at ha
  rw [List.ofFn_succ,List.prod_cons] at hb
  funext i
  cases i using Fin.cases with
  | zero => exact mul_right_cancel (ha.trans hb.symm)
  | succ i => exact congrFun ht i

theorem Loops.realizes {a : Fin r → J} (ha : Loops a) [Finite G] [Finite J]
    (hc : Nat.card G ^ (r - 1) ≤ Nat.card (J →* G)) :
    Realizes a G := by
  cases r with
  | zero =>
    intro b _
    exact ⟨1,fun i => Fin.elim0 i⟩
  | succ r =>
    let _ := FunLike.finite (J →* G)
    let f : (J →* G) → (Fin r → G) := fun φ i => φ (a i.succ)
    have hi : Injective f := fun φ ψ he =>
      ha.ext (congrFun (tail_prod (ha.prod_map φ) (ha.prod_map ψ) he))
    have hf : Bijective f := by
      refine (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,
        le_antisymm (Nat.card_le_card_of_injective _ hi) ?_⟩
      rw [Nat.card_fun,Nat.card_fin]
      exact hc
    intro b hb
    obtain ⟨φ,hφ⟩ := hf.surjective (fun i => b i.succ)
    exact ⟨φ,congrFun (tail_prod (ha.prod_map φ) hb hφ)⟩

end AWC.Sheets
