-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.WeightedTuples
public import AWC.RadicalSubgroup
public import AWC.Weights
public import Mathlib.Data.Finsupp.Multiset

/-!
# Generating tuples with a prescribed multiset of conjugacy classes

Assign an indeterminate to each class. A coefficient counts ordered tuples,
even when several punctures have the same label. The only quotient taken
here is by simultaneous conjugation.
-/

@[expose] public section
noncomputable section
namespace AWC.Block.Tuples
open Subgroup MulAction
open scoped MonoidAlgebra Classical

variable {G : Type*} [Group G] {n p : ℕ} {M : Multiset (ConjClasses G)}

def labels (a : Entries n G) : Multiset (ConjClasses G) :=
  ∑ i, {ConjClasses.mk (a.2.2 i)}

def singular (p : ℕ) (a : Entries n G) : Prop :=
  ∀ i, p ∣ orderOf (a.2.2 i)

/-- The punctures stay ordered. Only their multiset of classes is prescribed. -/
abbrev Prescribed (p n : ℕ) (M : Multiset (ConjClasses G)) :=
  {a : Entries n G // (relation a ∧ generated a = ⊤) ∧ singular p a ∧ labels a = M}

def conjugate (g : G) (a : Entries n G) : Entries n G :=
  (MulAut.conj g a.1, MulAut.conj g a.2.1, fun i => MulAut.conj g (a.2.2 i))

theorem conjugate_mem (g : G) (a : Prescribed p n M) :
    (relation (conjugate g a.val) ∧ generated (conjugate g a.val) = ⊤) ∧
      singular p (conjugate g a.val) ∧ labels (conjugate g a.val) = M := by
  obtain ⟨⟨h,hg⟩,hs,hm⟩ := a.property
  have he (x : G) : ConjClasses.mk (MulAut.conj g x) = ConjClasses.mk x :=
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,rfl⟩)).symm
  refine ⟨⟨?_,?_⟩,fun i => ?_,?_⟩
  · simpa only [relation,conjugate,map_list_prod,List.map_ofFn,map_mul,map_inv,
      Function.comp_def] using congrArg (MulAut.conj g) h
  · unfold generated at hg
    have h' := congrArg (Subgroup.map (MulAut.conj g).toMonoidHom) hg
    rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_insert_eq,← Set.range_comp,
      map_top_of_surjective _ (MulAut.conj g).surjective] at h'
    exact h'
  · exact (order_congr (he _)).symm ▸ hs i
  · simpa only [labels,conjugate,he] using hm

instance : MulAction G (Prescribed p n M) where
  smul g a := ⟨conjugate g a.val, conjugate_mem g a⟩
  one_smul a := Subtype.ext (show conjugate 1 a.val = a.val by simp [conjugate])
  mul_smul g h a := Subtype.ext (show conjugate (g*h) a.val = conjugate g (conjugate h a.val)
    by simp [conjugate, map_mul])

theorem stabilizer_eq_center (a : Prescribed p n M) :
    stabilizer G a = center G := by
  ext g
  rw [mem_center_iff,mem_stabilizer_iff,Subtype.ext_iff]
  change conjugate g a.val = a.val ↔ _
  simp only [conjugate, Prod.ext_iff, funext_iff]
  constructor
  · rintro ⟨hx,hy,hu⟩
    have e : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
      apply MonoidHom.eq_of_eqOn_dense a.property.1.2
      rintro x (rfl|rfl|⟨i,rfl⟩)
      · exact hx
      · exact hy
      · exact hu i
    intro x
    have h : MulAut.conj g x = x := DFunLike.congr_fun e x
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  intro h
  have e (x : G) : MulAut.conj g x = x := mul_inv_eq_iff_eq_mul.mpr (h x).symm
  exact ⟨e _,e _,fun i => e _⟩

variable [Finite G]

theorem card_orbits (p n : ℕ) (M : Multiset (ConjClasses G)) :
    Nat.card (Prescribed p n M) =
      (center G).index * Nat.card (orbitRel.Quotient G (Prescribed p n M)) := by
  let _ := Fintype.ofFinite (orbitRel.Quotient G (Prescribed p n M))
  rw [Nat.card_congr (selfEquivSigmaOrbits G (Prescribed p n M)),Nat.card_sigma]
  have e (a : Prescribed p n M) : Nat.card (orbit G a) = (center G).index := by
    rw [Nat.card_congr (orbitEquivQuotientStabilizer G a),stabilizer_eq_center,index_eq_card]
  simp [e,Nat.card_eq_fintype_card,mul_comm]

theorem monomial_weight (p : ℕ) (a : Entries n G) :
    weight (classVariables p G) a =
      if singular p a then MvPolynomial.monomial (labels a).toFinsupp 1 else 0 := by
  simp only [weight,classVariables,coeff_fromCoeffs]
  by_cases hs : singular p a
  · rw [ite_eq_left hs]
    simp only [ite_eq_left (hs _)]
    simpa only [labels,map_sum,Multiset.toFinsupp_singleton,Finset.prod_const_one,MvPolynomial.X]
      using (MvPolynomial.monomial_sum_prod Finset.univ
        (fun i => Finsupp.single (ConjClasses.mk (a.2.2 i)) 1) (fun _ => (1 : ℤ))).symm
  rw [ite_eq_right hs]
  obtain ⟨i,hi⟩ := not_forall.mp hs
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem coeff_total (p n : ℕ) (M : Multiset (ConjClasses G)) :
    (total n (classVariables p G) ⊤).coeff M.toFinsupp = (Nat.card (Prescribed p n M) : ℤ) := by
  let _ := Fintype.ofFinite (Entries n G)
  rw [total,tally_subtype,tally_sum,MvPolynomial.coeff_sum,Prescribed,
    Nat.card_eq_fintype_card,Fintype.card_subtype,← Finset.sum_boole]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : relation a ∧ generated a = ⊤
  · by_cases hs : singular p a <;>
      simp [h,hs,monomial_weight,MvPolynomial.coeff_monomial,eq_comm (a := M)]
  simp [h]

end AWC.Block.Tuples
