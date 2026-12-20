-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.SphereFinite
public import AWC.SphericalCardinal
public import Mathlib.FieldTheory.PrimitiveElement

/-! # Distinct roots after reduction control the Galois action -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Module Function Polynomial
variable {K L S T Γ : Type*} [Field K] [Field L] [Algebra K L]
    [Field S] [Field T] [Algebra S T]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : Valuation L Γ}
    {r : Reduction v S} {s : Reduction w T}

section
namespace Prolongation
variable (P : Prolongation r s) {q : (v.valuationSubring)[X]}

theorem val_poly (q : (v.valuationSubring)[X]) :
    (q.map P.inclusion).map w.valuationSubring.subtype =
      (q.map v.valuationSubring.subtype).map (algebraMap K L) := by
  rw [map_map,map_map,P.incl_val]

theorem res_poly (q : (v.valuationSubring)[X]) :
    (q.map P.inclusion).map s.hom =
      (q.map r.hom).map (algebraMap S T) := by
  rw [map_map,map_map,P.incl_res]

theorem splits_integral (hm : q.Monic)
    (h : ((q.map v.valuationSubring.subtype).map (algebraMap K L)).Splits) :
    (q.map P.inclusion).Splits := by
  rw [← P.val_poly] at h
  apply Splits.of_splits_map_of_injective w.valuationSubring.subtype_injective h
  intro x hx
  have he : w x ≤ 1 := by
    apply w.le_one_of_root_monic ((hm.map P.inclusion).map w.valuationSubring.subtype)
    · intro i _
      rw [coeff_map]
      exact ((q.map P.inclusion).coeff i).property
    · exact (mem_roots ((hm.map P.inclusion).map _).ne_zero).mp hx
  exact ⟨⟨x,he⟩,rfl⟩

include P in
theorem splits_residue (hm : q.Monic)
    (h : ((q.map v.valuationSubring.subtype).map (algebraMap K L)).Splits) :
    ((q.map r.hom).map (algebraMap S T)).Splits := by
  rw [← P.res_poly]
  exact (P.splits_integral hm h).map _

theorem acts_on_roots (hm : q.Monic)
    (h : ((q.map v.valuationSubring.subtype).map (algebraMap K L)).Splits)
    (hs : (q.map r.hom).Separable) (g : Gal(L/K)) (hg : Preserves w g)
    (ha : ∀ y ∈ (q.map r.hom).rootSet T, P.act hg y = y)
    {x : L} (hx : x ∈ (q.map v.valuationSubring.subtype).rootSet L) : g x = x := by
  let f := q.map P.inclusion
  have hf := hm.map P.inclusion
  have hd := nodup_roots (Separable.map (f := algebraMap S T) hs)
  rw [← P.res_poly,(P.splits_integral hm h).roots_map_of_ne_zero (hf.map _).ne_zero] at hd
  have hv : ∀ z : L, z ∈ (q.map v.valuationSubring.subtype).rootSet L →
      ∃ b : w.valuationSubring, b ∈ f.roots ∧ b.val = z := by
    intro z hz
    have ht := mem_aroots.mpr (mem_rootSet.mp hz)
    rw [aroots,← P.val_poly,(P.splits_integral hm h).roots_map_of_ne_zero (hf.map _).ne_zero,
      Multiset.mem_map] at ht
    exact ht
  obtain ⟨a,haa,rfl⟩ := hv x hx
  obtain ⟨b,hb,he⟩ := hv (g a.val) (mem_rootSet.mpr ⟨(hm.map _).ne_zero,by
    rw [aeval_algHom_apply,(mem_rootSet.mp hx).2,map_zero]⟩)
  have ht : s.hom a ∈ (q.map r.hom).rootSet T := by
    apply mem_rootSet.mpr
    rw [← P.eval_res,show f.eval a = 0 from (mem_roots hf.ne_zero).mp haa,map_zero]
    exact ⟨(hm.map _).ne_zero,rfl⟩
  have he' : s.hom b = s.hom a := by
    change s.red b.val = s.red a.val
    rw [he,← P.act_red hg a.property]
    exact ha _ ht
  exact he.symm.trans (congrArg Subtype.val (Multiset.inj_on_of_nodup_map hd b hb a haa he'))

end Prolongation

end

/-! ## Galois comparison for a splitting field with separable reduction -/

namespace Prolongation
variable (P : Prolongation r s) {q : (v.valuationSubring)[X]}

variable [FiniteDimensional K L]
include P

theorem preserves (hs : Spherical v) (ho : Surjective v) (g : Gal(L/K)) :
    Preserves w g := by
  have h : w.comap g.toRingEquiv.toRingHom = w :=
    unique_extension hs ho (fun b => by
      change w (g (algebraMap K L b)) = _
      rw [g.commutes,P.over]) P.over
  exact fun x => DFunLike.congr_fun h x

variable [IsGalois K L]
theorem compare_action (hs : Spherical v) (ho : Surjective v)
    (hi : Injective (P.action (P.preserves hs ho))) :
    IsGalois S T ∧ Bijective (P.action (P.preserves hs ho)) := by
  let _ := P.finite ho
  have he : Nat.card Gal(T/S) = finrank S T := by
    refine le_antisymm (by rw [Nat.card_eq_fintype_card];exact AlgEquiv.card_le) ?_
    rw [P.degree hs ho,← IsGalois.card_aut_eq_finrank K L]
    exact Nat.card_le_card_of_injective _ hi
  refine ⟨IsGalois.of_card_aut_eq_finrank _ _ he,
    (Nat.bijective_iff_injective_and_card _).mpr ⟨hi,?_⟩⟩
  rw [IsGalois.card_aut_eq_finrank K L,he,P.degree hs ho]

theorem unramified (hs : Spherical v) (ho : Surjective v) (hm : q.Monic)
    [IsSplittingField K L (q.map v.valuationSubring.subtype)] (hf : (q.map r.hom).Separable) :
    IsSplittingField S T (q.map r.hom) ∧ Bijective (P.action (P.preserves hs ho)) := by
  let g := q.map v.valuationSubring.subtype
  let f := q.map r.hom
  let a := P.action (P.preserves hs ho)
  have hh (σ : Gal(L/K)) (ha : ∀ y ∈ f.rootSet T, a σ y = y) : σ = 1 := by
    have h : σ.toAlgHom = (1 : Gal(L/K)).toAlgHom :=
      AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet L g) fun _ hx =>
        P.acts_on_roots hm (IsSplittingField.splits L g) hf σ (P.preserves hs ho σ) ha hx
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  have hi : Injective a := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply eq_bot_iff.mpr
    intro σ hσ
    have he : a σ = 1 := hσ
    exact Subgroup.mem_bot.mpr (hh σ fun y _ => by rw [he];rfl)
  obtain ⟨hg,hb⟩ := P.compare_action hs ho hi
  let _ := P.finite ho
  let F := IntermediateField.adjoin S (f.rootSet T)
  have he : F.fixingSubgroup = ⊥ := by
    apply eq_bot_iff.mpr
    intro σ hσ
    obtain ⟨τ,rfl⟩ := hb.surjective σ
    have ht := hh τ fun y hy => (F.mem_fixingSubgroup_iff _).mp hσ y
      (IntermediateField.subset_adjoin _ _ hy)
    rw [ht,map_one]
    exact Subgroup.one_mem _
  refine ⟨isSplittingField_iff_intermediateField.mpr
    ⟨P.splits_residue hm (IsSplittingField.splits L g),?_⟩,hb⟩
  change F = ⊤
  rw [← IsGalois.fixedField_fixingSubgroup F,he,IntermediateField.fixedField_bot]

end Prolongation

end

/-! ## Lifting finite Galois extensions and automorphisms from the residue field -/

section
open Module Function Polynomial
universe u
variable {K : Type u} {S Γ : Type*} [Field K] [Field S]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem galois_lift [CharZero K] (r : Reduction v S)
    (hs : Spherical v) (ho : Surjective v) (hr : RootClosed v)
    (F : Type*) [Field F] [Algebra S F] [FiniteDimensional S F] [IsGalois S F] :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (w : Valuation L Γ) (t : Reduction w F)
      (P : Prolongation r t), Bijective (P.action (P.preserves hs ho)) := by
  obtain ⟨b,hb⟩ := Field.exists_primitive_element S F
  have hI := Algebra.IsIntegral.isIntegral (R := S) b
  obtain ⟨q,hq,_,hm⟩ := r.lift_monic (minpoly.monic hI)
  let g := q.map v.valuationSubring.subtype
  let L := g.SplittingField
  have _ : IsGalois K L := ⟨⟩
  obtain ⟨w,hw⟩ := extend v hr L
  let s := Reduction.canonical w
  let T := Reduction.Residue w
  obtain ⟨i,hi⟩ := reduce_map r s (algebraMap K L) hw
  let _ := i.toAlgebra
  have P : Prolongation r s := ⟨hw,fun a ha => (hi a ha).symm⟩
  have hsep : (q.map r.hom).Separable := by
    rw [hq]
    exact Algebra.IsSeparable.isSeparable S b
  have _ : IsSplittingField S T (q.map r.hom) := (P.unramified hs ho hm hsep).1
  have _ : IsSplittingField S F (q.map r.hom) := by
    rw [hq,isSplittingField_iff_intermediateField]
    refine ⟨IsGalois.splits S b,top_unique ?_⟩
    rw [← hb]
    exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.subset_adjoin _ _ (mem_rootSet.mpr
        ⟨minpoly.ne_zero hI,minpoly.aeval S b⟩))
  let e : T ≃ₐ[S] F := (IsSplittingField.algEquiv T (q.map r.hom)).trans
    (IsSplittingField.algEquiv F (q.map r.hom)).symm
  let t := s.change e.toRingEquiv
  have Q : Prolongation r t := by
    refine ⟨hw,fun a ha => ?_⟩
    change e (s.red (algebraMap K L a)) = _
    rw [P.restrict _ ha,e.commutes]
  exact ⟨L,inferInstance,inferInstance,inferInstance,inferInstance,w,t,Q,
    (Q.unramified hs ho hm hsep).2⟩

end

/-! ## A spherically complete mixed characteristic field of the desired size -/

open Module Function Cardinal
variable {A K L Γ κ S T : Type} [Field A] [Field K] [Field L] [Field κ] [Field S] [Field T]
    [LinearOrderedCommGroupWithZero Γ] {a : Valuation A Γ} {v : Valuation K Γ} {w : Valuation L Γ}

structure Complete (v : Valuation K Γ) : Prop where
  char : CharZero K
  card : #K = 𝔠
  onto : Surjective v
  root : RootClosed v
  spherical : Spherical v

theorem continuum_algebraic (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (h : #K = 𝔠) : #L = 𝔠 := by
  refine le_antisymm ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans ?_) ?_
  · rw [h];exact max_le le_rfl aleph0_le_continuum
  · rw [← h];exact mk_le_of_injective (algebraMap K L).injective

theorem Complete.finite [Algebra K L] [FiniteDimensional K L]
    (h : Complete v) (hw : ∀ b, w (algebraMap K L b) = v b) : Complete w := by
  let _ := h.char
  refine ⟨Algebra.charZero_of_charZero K L,continuum_algebraic L h.card,fun γ => ?_,
    root_finite h.onto h.root hw,spherical_finite h.spherical h.onto hw⟩
  obtain ⟨b,rfl⟩ := h.onto γ
  exact ⟨_,hw b⟩

theorem mixed_field [IsAlgClosed A] [Countable A] [Countable Γ] [Countable κ]
    [CharZero A] {p : ℕ} [Fact p.Prime] (r : Reduction a κ) (ho : Surjective a) (hp : a p < 1)
    (S : Type) [Field S] [Countable S] [Algebra κ S] :
    ∃ (K : Type) (_ : Field K) (_ : Algebra A K) (v : Valuation K Γ) (q : Reduction v S),
      Prolongation r q ∧ Complete v := by
  obtain ⟨K,_,_,v,q,h,hs,⟨i⟩⟩ := prescribe r S
  have hl : 0 < v (algebraMap A K (p:A)) := by
    rw [h.over]
    exact pos_of_ne_zero (a.ne_zero_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have he := spherical_card hs hl ((h.over p).trans_lt hp)
  refine ⟨K,inferInstance,inferInstance,v,q,h,Algebra.charZero_of_charZero A K,
    le_antisymm ((mk_le_of_injective i.injective).trans (hyper_bound A)) he,fun γ => ?_,
    root_finite ho (closed_values a) h.over,hs⟩
  obtain ⟨b,rfl⟩ := ho γ
  exact ⟨_,h.over b⟩

end AWC.Valued
