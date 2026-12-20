-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.HyperResidue
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Algebraic.Cardinality
public import AWC.UniversalResidue
public import Mathlib.SetTheory.Cardinal.Continuum

/-! # A countable algebraically closed field of mixed characteristic -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Function IntermediateField Filter
universe u
variable {A : Type u} {Γ κ : Type*} [Field A] [Field κ]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation A Γ}

open Cardinal Valuation.HasExtension

theorem closed_values [IsAlgClosed A] (v : Valuation A Γ) : RootClosed v := by
  intro b n hn
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq b hn
  exact ⟨c,by rw [← map_pow,hc]⟩

theorem Reduction.charP (r : Reduction v κ) {p : ℕ} [Fact p.Prime] (h : v p < 1) :
    CharP κ p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  rw [← map_natCast r.hom]
  apply (r.zero _).mpr
  · simpa using h
  · exact (p : v.valuationSubring).property

theorem countable_algebraic (K L : Type u) [Field K] [Field L] [Countable K]
    [Algebra K L] [Algebra.IsAlgebraic K L] : Countable L :=
  mk_le_aleph0_iff.mp ((Algebra.IsAlgebraic.cardinalMk_le_max K L).trans
    (max_le mk_le_aleph0 le_rfl))

theorem padic_seed (p : ℕ) [Fact p.Prime] :
    ∃ (Γ : Type) (_ : LinearOrderedCommGroupWithZero Γ) (_ : Countable Γ)
      (v : Valuation (AlgebraicClosure ℚ) Γ),
      Surjective v ∧ RootClosed v ∧ v p < 1 ∧
      Countable (Reduction.Residue v) ∧ IsAlgClosed (Reduction.Residue v) ∧
      CharP (Reduction.Residue v) p := by
  let A := AlgebraicClosure ℚ
  let _ := countable_algebraic ℚ A
  obtain ⟨R,hr⟩ := extend_ring (Rat.padicValuation p) A
  let v := R.valuation
  let r := Reduction.canonical v
  have hp : v p < 1 := by
    rw [← map_natCast (algebraMap ℚ A),val_map_lt_one_iff (Rat.padicValuation p) v,
      Rat.padicValuation_self,WithZero.exp_lt_one_iff]
    exact neg_one_lt_zero
  exact ⟨_,inferInstance,R.valuation_surjective.countable,v,R.valuation_surjective,
    closed_values v,hp,r.hom_surjective.countable,r.algClosed,r.charP hp⟩

end

/-! ## A maximal intermediate field with prescribed residue is spherical -/

section
open Function IntermediateField
variable {K L Γ T : Type*} [Field K] [Field L] [Field T] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation L Γ} {s : Reduction w T} {H : Subfield T}

theorem Approx.unitTimes {z : L} {b : K} (h : Approx w z (algebraMap K L b))
    (s : Reduction w T) (H : Subfield T) : UnitTimes K s H z := by
  have e := (Approx.refl (v := w) h.left).div h
  rw [div_self h.left] at e
  have hu : w (z / algebraMap K L b) = 1 := by
    rw [map_div₀,h.value,div_self h.pos.ne']
  refine ⟨b,_,hu,?_,(mul_div_cancel₀ _ h.right).symm⟩
  have he : s.red (z / algebraMap K L b) = s.red 1 :=
    (s.eq hu.le (map_one w).le).mpr (e.trans_eq (map_one w))
  rw [he,s.one]
  exact H.one_mem

theorem admissible_meets [IsAlgClosed L] {M : IntermediateField K L}
    (hM : Maximal (Admissible s H) M) {I : Type*} [Nonempty I] {a : I → M} {r : I → Γ}
    (h : ∃ x, Inside w a r x) : ∃ x : M, Inside w a r x.val := by
  obtain ⟨y,hy,ht⟩ := immediate_point h
  let N := M⟮y⟯.restrictScalars K
  have hn : Admissible s H N := by
    intro z hz
    by_cases h₀ : z = 0
    · simpa [h₀] using UnitTimes.base s H (0:K)
    obtain ⟨b,hb⟩ := ht z hz h₀
    exact hM.prop.trans (hb.unitTimes (b := b) s H)
  have hle : N ≤ M := hM.le_of_ge hn fun z hz =>
    M⟮y⟯.algebraMap_mem (⟨z,hz⟩ : M)
  exact ⟨⟨y,hle (mem_adjoin_simple_self M y)⟩,hy⟩

namespace Hyper
open Filter
omit [Algebra K L] in
theorem prescribed_spherical [Algebra K (Hyper L)] [IsAlgClosed L] [Countable Γ]
    {v : Valuation L Γ} {M : IntermediateField K (Hyper L)}
    {s : Reduction (val v) T} (hM : Maximal (Admissible s H) M) {t : Valuation M Γ}
    (ht : ∀ x : M, Germ.const (t x) = val v x.val) :
    Spherical t := by
  apply spherical_countable
  intro I hn a r h
  have he (i j : I) : val v ((a i).val - (a j).val) ≤
        max (Germ.const (r i)) (Germ.const (r j)) := by
    rw [← Germ.const_sup]
    exact (ht (a i-a j)).symm.trans_le (Germ.const_le (h i j))
  obtain ⟨x,hx⟩ := intersect v (fun i => (a i).val) (fun i => Germ.const (r i)) he
  obtain ⟨y,hy⟩ := admissible_meets hM (a := a) (r := fun i => Germ.const (r i)) ⟨x,hx⟩
  refine ⟨y,fun i => ?_⟩
  rw [← Germ.const_le_iff (l := U),ht]
  exact hy i

end Hyper

end

/-! ## Pulling back a residue presentation along field embeddings -/

section
open Function IntermediateField
variable {K L Γ T : Type*} [Field K] [Field L] [Field T] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ]
    {w : Valuation L Γ} {s : Reduction w T} {H : Subfield T}

variable {S Δ : Type*} [Field S] [LinearOrderedCommGroupWithZero Δ] {v : Valuation K Δ}

theorem Reduction.pullback (s : Reduction w T) (f : S →+* T)
    (h : ∀ x, v x ≤ 1 ↔ w (algebraMap K L x) ≤ 1)
    (h' : ∀ x, v x < 1 ↔ w (algebraMap K L x) < 1)
    (hi : ∀ x, v x ≤ 1 → s.red (algebraMap K L x) ∈ f.fieldRange)
    (ho : ∀ b : S, ∃ x, v x ≤ 1 ∧ s.red (algebraMap K L x) = f b) :
    ∃ r : Reduction v S, ∀ x, v x ≤ 1 → f (r.red x) = s.red (algebraMap K L x) := by
  choose! a ha using (show ∀ x, v x ≤ 1 → ∃ y, f y = s.red (algebraMap K L x) from hi)
  refine ⟨⟨a,fun {x y} hx hy => f.injective ?_,fun {x y} hx hy => f.injective ?_,
    fun {x} hx => ?_,f.injective ?_,fun b => ?_⟩,ha⟩
  · rw [ha _ (v.map_add_le hx hy),map_add,map_add,ha _ hx,ha _ hy,s.add ((h _).mp hx) ((h _).mp hy)]
  · have he : v (x*y) ≤ 1 := by
      rw [map_mul];exact (mul_le_mul_of_nonneg_right hx zero_le).trans (by rwa [one_mul])
    rw [ha _ he,map_mul,map_mul,ha _ hx,ha _ hy,s.mul ((h _).mp hx) ((h _).mp hy)]
  · rw [← map_eq_zero_iff f f.injective,ha _ hx,s.zero ((h _).mp hx),h']
  · rw [ha _ (map_one v).le,map_one,s.one,map_one]
  · obtain ⟨x,hx,he⟩ := ho b
    exact ⟨x,hx,f.injective ((ha x hx).trans he)⟩

end

/-! ## Realising an arbitrary countable residue extension with unchanged values -/

section
open Function IntermediateField Filter
universe u
variable {A : Type u} {Γ κ : Type*} [Field A] [Field κ]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation A Γ}

open scoped Hyper

theorem prescribe [IsAlgClosed A] [Countable Γ] [Countable κ] (r : Reduction v κ)
    (F : Type*) [Field F] [Countable F] [Algebra κ F] :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra A K) (w : Valuation K Γ) (s : Reduction w F),
      Prolongation r s ∧ Spherical w ∧ Nonempty (K ↪ Hyper A) := by
  let _ := (Hyper.embed A).toAlgebra
  have _ := r.algClosed
  obtain ⟨f,hf⟩ := Hyper.embed_extension κ F
  let b := Hyper.residue r
  let a := Hyper.val v
  have ht (c : A) (_ : a (algebraMap A (Hyper A) c) ≤ 1) :
      b.red (algebraMap A (Hyper A) c) ∈ f.fieldRange := ⟨_,hf (r.red c)⟩
  obtain ⟨M,hm⟩ := maximal_admissible A b f.fieldRange
  have hu (x : M) : ∃ γ : Γ, Germ.const γ = a x.val := by
    obtain ⟨c,hc⟩ := (hm.prop x.val x.property).value
    exact ⟨v c,(Hyper.val_const v c).symm.trans hc⟩
  obtain ⟨w,hw⟩ := Hyper.standard (a.comap M.val.toRingHom) hu
  have hv (x : M) : w x ≤ 1 ↔ a x.val ≤ 1 := by
    rw [← Germ.const_le_iff (l := U),hw]
    rfl
  have hv' (x : M) : w x < 1 ↔ a x.val < 1 := by
    rw [← Germ.const_lt_iff (φ := hyperfilter ℕ),hw]
    rfl
  have ho (y : F) : ∃ x : M, w x ≤ 1 ∧ b.red x.val = f y := by
    obtain ⟨x,hx,he⟩ := residue_onto ht hm ⟨f y,y,rfl⟩
    exact ⟨x,(hv x).mpr hx,he⟩
  obtain ⟨s,hs⟩ := b.pullback f hv hv'
    (fun x hx => (hm.prop x.val x.property).residue ht ((hv x).mp hx)) ho
  have he (c : A) : w (algebraMap A M c) = v c :=
    Germ.const_inj.mp ((hw _).trans (Hyper.val_const v _))
  refine ⟨M,inferInstance,inferInstance,w,s,⟨he,fun c hc => f.injective ?_⟩,
    Hyper.prescribed_spherical hm hw,⟨⟨Subtype.val,Subtype.val_injective⟩⟩⟩
  rw [hs _ ((he c).trans_le hc),hf]
  rfl

end

/-! ## The lifted field has the cardinality of the continuum -/

open Function Cardinal
variable {K : Type} [Field K] {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ}

theorem hyper_bound (A : Type) [Countable A] : #(Hyper A) ≤ 𝔠 := by
  have hs : Surjective (fun b : ℕ → A => (b : Hyper A)) := Hyper.repr
  apply (mk_le_of_surjective hs).trans
  rw [mk_arrow,lift_id,lift_id,mk_nat,← aleph0_power_aleph0]
  exact power_le_power_right mk_le_aleph0

def initial (t : K) (a : ℕ → Bool) (n : ℕ) : K :=
  ∑ i ∈ Finset.range n, if a i then t^i else 0

theorem digits (hs : Spherical v) {t : K} (hp : 0 < v t) (ht : v t < 1) (a : ℕ → Bool) :
    ∃ x : K, ∀ n : ℕ, v (x - initial t a n) ≤ v t ^ n := by
  have he (m n : ℕ) (hm : m ≤ n) : v (initial t a n - initial t a m) ≤ v t ^ m := by
    induction n,hm using Nat.le_induction with
    | base => rw [sub_self,map_zero]; exact zero_le
    | succ n hm ih =>
      rw [initial,Finset.sum_range_succ,add_sub_right_comm]
      apply v.map_add_le ih
      split
      · rw [map_pow]
        rcases hm.eq_or_lt with rfl | h
        · exact le_rfl
        exact (pow_lt_pow_right_of_lt_one₀ hp ht h).le
      rw [map_zero];exact zero_le
  obtain ⟨x,hx⟩ := hs (Set.range (fun n : ℕ => (initial t a n,v t ^ n))) (by
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    rcases le_total n m with h | h
    · exact le_max_of_le_right (he n m h)
    rw [v.map_sub_swap]
    exact le_max_of_le_left (he m n h))
  exact ⟨x,fun n => hx _ ⟨n,rfl⟩⟩

theorem spherical_card (hs : Spherical v) {t : K} (hp : 0 < v t) (ht : v t < 1) :
    𝔠 ≤ #K := by
  choose x hx using digits hs hp ht
  have hi : Injective x := by
    intro a b hab
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have he : initial t a n = initial t b n := Finset.sum_congr rfl fun i hi => by
        rw [ih i (Finset.mem_range.mp hi)]
      have hl := v.map_sub_le (hx b (n+1)) (hab ▸ hx a (n+1) :
        v (x b - initial t a (n+1)) ≤ v t ^ (n+1))
      rw [sub_sub_sub_cancel_left,initial,initial,Finset.sum_range_succ,Finset.sum_range_succ,
        show (∑ i ∈ Finset.range n, if a i then t^i else 0) = _ from he] at hl
      have hn := (pow_lt_pow_right_of_lt_one₀ hp ht (Nat.lt_succ_self n)).not_ge
      cases ha : a n <;> cases hb : b n <;> try rfl
      all_goals exact (hn (by simpa [ha,hb,initial,map_pow] using hl)).elim
  simpa [mk_arrow,mk_bool,two_power_aleph0] using mk_le_of_injective hi

end AWC.Valued
