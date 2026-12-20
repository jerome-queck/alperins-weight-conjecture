-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.UnitTimes

/-! # Lifting a prescribed root even when the leading coefficient vanishes in the residue field -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Polynomial Function
variable {K S Γ : Type*} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

namespace Reduction
variable (r : Reduction v S)

theorem distance_root [IsAlgClosed K] {g : K[X]} {x y : K} (hx : v x ≤ 1) (hy : v y ≤ 1)
    (h : v (g.eval x) < v (g.eval y)) :
    ∃ z : K, g.IsRoot z ∧ v (x-z) < 1 := by
  by_contra! he
  have hn : g ≠ 0 := by rintro rfl;simp at h
  have hle (z : K) (hz : z ∈ g.roots) : v (y-z) ≤ v (x-z) := by
    rw [← sub_add_sub_cancel y x z]
    exact (v.map_add _ _).trans (max_le ((v.map_sub _ _).trans
      ((max_le hy hx).trans (he _ ((mem_roots hn).mp hz)))) le_rfl)
  apply h.not_ge
  rw [(IsAlgClosed.splits g).eval_eq_prod_roots,(IsAlgClosed.splits g).eval_eq_prod_roots,
    map_mul,map_mul]
  apply mul_le_mul' le_rfl
  suffices ∀ s : Multiset K, (∀ z ∈ s, v (y-z) ≤ v (x-z)) →
      v (s.map (y-·)).prod ≤ v (s.map (x-·)).prod from this g.roots hle
  intro s hs
  induction s using Multiset.induction_on with
  | empty => exact le_rfl
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,map_mul,map_mul]
    exact mul_le_mul' (hs _ (Multiset.mem_cons_self _ _))
      (ih fun z hz => hs _ (Multiset.mem_cons_of_mem hz))

theorem lift_any_root [IsAlgClosed K] {f : (v.valuationSubring)[X]}
    (hf : f.map r.hom ≠ 0) {b : S} (hb : (f.map r.hom).IsRoot b) :
    ∃ a : v.valuationSubring, f.IsRoot a ∧ r.hom a = b := by
  have := r.algClosed
  have hen : ∃ c : S, (f.map r.hom).eval c ≠ 0 := by
    by_contra! he
    exact hf (Polynomial.funext (fun c => (he c).trans eval_zero.symm))
  obtain ⟨c,hc⟩ := hen
  obtain ⟨x,rfl⟩ := r.hom_surjective b
  obtain ⟨y,rfl⟩ := r.hom_surjective c
  rw [IsRoot.def,eval_map_apply] at hb
  rw [eval_map_apply] at hc
  let i := v.valuationSubring.subtype
  have he : v ((f.map i).eval (i x)) < v ((f.map i).eval (i y)) := by
    rw [eval_map_apply,eval_map_apply]
    exact ((r.zero (f.eval x).property).mp hb).trans_eq
      (Reduction.unit (f.eval y).property (s:=r) hc).symm
  obtain ⟨z,hz,he'⟩ := distance_root x.property y.property he
  have hv : v z ≤ 1 := by
    rw [← sub_sub_cancel x.val z]
    exact (v.map_sub _ _).trans (max_le x.property he'.le)
  let a : v.valuationSubring := ⟨z,hv⟩
  refine ⟨a,v.valuationSubring.subtype_injective ?_,((r.eq x.property hv).mpr he').symm⟩
  rw [← eval_map_apply,map_zero]
  exact hz

end Reduction
end AWC.Valued
