-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.HyperBalls
public import AWC.Ultrametric

/-! # Approximation of a polynomial by its value at a ball centre -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Polynomial IntermediateField
variable {K L Γ I : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ}

section
def Inside (v : Valuation L Γ) (a : I → K) (r : I → Γ) (x : L) : Prop :=
  ∀ i, v (x - algebraMap K L (a i)) ≤ r i

variable {a : I → K} {r : I → Γ} {x : L} [Nonempty I]

theorem Inside.far (hx : Inside v a r x) (s : Multiset L)
    (h : ∀ b ∈ s, ¬ Inside v a r b) :
    ∃ i, ∀ b ∈ s, r i < v (x-b) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨Classical.arbitrary I,by simp⟩
  | @cons b s ih =>
    obtain ⟨i,hi⟩ := ih fun z hz => h z (Multiset.mem_cons_of_mem hz)
    obtain ⟨j,hj⟩ := not_forall.mp (h b (Multiset.mem_cons_self _ _))
    have he : r j < v (x-b) := by
      have hh := v.map_sub_eq_of_lt_right ((hx j).trans_lt (lt_of_not_ge hj))
      rw [sub_sub_sub_cancel_right] at hh
      exact (lt_of_not_ge hj).trans_eq hh.symm
    obtain ⟨k,hk,hk'⟩ : ∃ k, r k ≤ r i ∧ r k ≤ r j :=
      (le_total (r i) (r j)).elim (fun h => ⟨i,le_rfl,h⟩) fun h => ⟨j,h,le_rfl⟩
    exact ⟨k,fun z hz => (Multiset.mem_cons.mp hz).elim
      (fun e => e.symm ▸ hk'.trans_lt he) (fun hz => hk.trans_lt (hi z hz))⟩

theorem Inside.approx_eval [IsAlgClosed L] (hx : Inside v a r x) {f : K[X]}
    (hf : f ≠ 0) (h : ∀ z, Inside v a r z → aeval z f ≠ 0) :
    ∃ c : K, Approx v (aeval x f) (algebraMap K L c) := by
  let g := f.map (algebraMap K L)
  have hg : g ≠ 0 := Polynomial.map_ne_zero hf
  have hh (b : L) (hb : b ∈ g.roots) : ¬ Inside v a r b := by
    intro he
    apply h b he
    rw [← eval_map_algebraMap]
    exact (mem_roots hg).mp hb
  obtain ⟨i,hi⟩ := hx.far _ hh
  refine ⟨aeval (a i) f,?_⟩
  rw [← aeval_algebraMap_apply L,← eval_map_algebraMap,← eval_map_algebraMap,
    (IsAlgClosed.splits g).eval_eq_prod_roots,(IsAlgClosed.splits g).eval_eq_prod_roots]
  apply (Approx.refl (leadingCoeff_ne_zero.mpr hg)).mul
  apply Approx.prod
  intro b hb
  rw [Approx,sub_sub_sub_cancel_right,v.map_sub_swap]
  exact (hx i).trans_lt (hi b hb)

end

/-! ## Choosing a point which generates an immediate extension -/

variable {a : I → K} {r : I → Γ} [Nonempty I] [IsAlgClosed L]

theorem approx_point (h : ∃ x, Inside v a r x) :
    ∃ y, Inside v a r y ∧ ∀ f : K[X], aeval y f ≠ 0 →
      ∃ c : K, Approx v (aeval y f) (algebraMap K L c) := by
  classical
  let test (n : ℕ) := ∃ f : K[X], f ≠ 0 ∧ f.natDegree = n ∧ ∃ z, Inside v a r z ∧ aeval z f = 0
  by_cases ht : ∃ n, test n
  · obtain ⟨f,hf,hd,y,hy,he⟩ := Nat.find_spec ht
    refine ⟨y,hy,fun g hg => ?_⟩
    have hm : aeval y (g%f) = aeval y g := by
      simpa only [map_add,map_mul,he,zero_mul,add_zero] using
        congrArg (aeval y) (EuclideanDomain.mod_add_div g f)
    have hn : g%f ≠ 0 := fun h₀ => hg (hm.symm.trans (by rw [h₀,map_zero]))
    rw [← hm]
    apply hy.approx_eval hn
    intro z hz h₀
    have hlt := natDegree_lt_natDegree hn (degree_mod_lt g hf)
    rw [hd] at hlt
    exact Nat.find_min ht hlt ⟨_,hn,rfl,z,hz,h₀⟩
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx,fun f hf => ?_⟩
  have hn : f ≠ 0 := fun e => hf (by rw [e,map_zero])
  exact hx.approx_eval hn (fun z hz he => ht ⟨_,_,hn,rfl,z,hz,he⟩)

theorem immediate_point (h : ∃ x, Inside v a r x) :
    ∃ y, Inside v a r y ∧ ∀ z ∈ K⟮y⟯, z ≠ 0 →
      ∃ c : K, Approx v z (algebraMap K L c) := by
  obtain ⟨y,hy,hf⟩ := approx_point h
  refine ⟨y,hy,fun z hz hn => ?_⟩
  obtain ⟨f,g,rfl⟩ := (mem_adjoin_simple_iff K z).mp hz
  obtain ⟨b,hb⟩ := hf f (fun e => hn (by rw [e,zero_div]))
  obtain ⟨c,hc⟩ := hf g (fun e => hn (by rw [e,div_zero]))
  exact ⟨b/c,by rw [map_div₀]; exact hb.div hc⟩

end

/-! ## Recovering a valuation in the original value group -/

open Filter IntermediateField
variable {K L Γ : Type*} [Field K] [Field L] [LinearOrderedCommGroupWithZero Γ]

theorem spherical_countable [Countable Γ] (v : Valuation K Γ)
    (h : ∀ (I : Set Γ) [Nonempty I] (a : I → K) (r : I → Γ),
      (∀ i j, v (a i - a j) ≤ max (r i) (r j)) → ∃ x, ∀ i, v (x-a i) ≤ r i) :
    Spherical v := by
  intro s hs
  rcases s.eq_empty_or_nonempty with rfl | ⟨⟨y,g⟩,hy⟩
  · exact ⟨0,by simp⟩
  let I := Prod.snd '' s
  have hn : Nonempty I := ⟨⟨g,⟨(y,g),hy,rfl⟩⟩⟩
  have hex (i : I) : ∃ a, (a,i.val) ∈ s := by
    obtain ⟨⟨a,b⟩,hm,he⟩ := i.property
    exact ⟨a,he ▸ hm⟩
  choose a ha using hex
  obtain ⟨x,hx⟩ := h I a Subtype.val (fun i j => hs _ (ha i) _ (ha j))
  refine ⟨x,?_⟩
  rintro ⟨z,b⟩ hz
  let i : I := ⟨b,_,hz,rfl⟩
  have hh : v (a i-z) ≤ b := (hs _ (ha i) _ hz).trans (max_le le_rfl le_rfl)
  exact (show x - z = x - a i + (a i-z) by abel) ▸ (v.map_add_le (hx i) hh)

namespace Hyper

def embed (K : Type*) [Field K] : K →+* Hyper K where
  toFun := Germ.const
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem standard (v : Valuation K (Hyper Γ))
    (h : ∀ x : K, ∃ γ : Γ, Germ.const γ = v x) :
    ∃ w : Valuation K Γ, ∀ x, Germ.const (w x) = v x := by
  choose f hf using h
  have hm : ∀ x y, f (x*y) = f x * f y := by
    intro x y
    apply (Germ.const_inj (l := U)).mp
    change Germ.const (l := U) (f (x*y)) = Germ.const (f x) * Germ.const (f y)
    rw [hf,hf,hf,map_mul]
  have hle (x y : K) : f x ≤ f y ↔ v x ≤ v y := by
    rw [← hf,← hf,Germ.const_le_iff]
  refine ⟨{ toFun := f
            map_zero' := Germ.const_inj.mp ((hf 0).trans (map_zero v))
            map_one' := Germ.const_inj.mp ((hf 1).trans (map_one v))
            map_mul' := hm
            map_add_le_max' := ?_ },hf⟩
  intro x y
  exact le_max_iff.mpr ((le_max_iff.mp (v.map_add x y)).imp (hle _ _).mpr (hle _ _).mpr)

end Hyper

end AWC.Valued
