-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.MatchConjugates
public import AWC.BranchIndex
public import AWC.StandardValues

/-! # Symmetries and finite extensions of spherical fields -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Function
variable {B Y E L Γ : Type*} [Field B] [Field Y] [Field E] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ} {w : Valuation Y Γ}
    {r : Reduction u E} {s : Reduction w L}

/-! ## Lifting a symmetry through the residue of a Galois cover -/

open Curve
variable [Algebra B Y] [Algebra E L]
    {τ : Y ≃+* Y} {σ : B ≃+* B} {ρ : E ≃+* E} {δ : L ≃+* L}

theorem Prolongation.extends_motion (P : Prolongation r s)
    (h : Extends τ σ) (ht : Lifts s τ δ) (hs : Lifts r σ ρ) :
    Extends δ ρ := by
  intro a
  obtain ⟨x,hx,rfl⟩ := r.onto a
  rw [← P.restrict _ hx,ht.red _ (by rw [P.over];exact hx),h,
    P.restrict _ (by rw [hs.val]; exact hx),hs.red _ hx]

theorem Prolongation.exists_extension [FiniteDimensional B Y] [IsGalois B Y]
    (P : Prolongation r s) (ho : Surjective u) (h : Extends τ σ) (hs : Lifts r σ ρ) :
    ∃ δ : L ≃+* L, Extends δ ρ := by
  let t := w.comap τ.toRingHom
  have ht (b : B) : t (algebraMap B Y b) = u b := by
    change w (τ (algebraMap B Y b)) = _
    rw [h,P.over,hs.val]
  obtain ⟨g,hg⟩ := prolongation_orbit ho P.over ht
  let f := g.symm.toRingEquiv.trans τ
  have hf (y : Y) : w (f y) = w y := by
    change t (g.symm y) = _
    rw [← hg,g.apply_symm_apply]
  have he : Extends f σ := by
    intro b
    change τ (g.symm (algebraMap B Y b)) = _
    rw [g.symm.commutes,h]
  obtain ⟨δ,hδ⟩ := reduce_motion s f hf
  exact ⟨δ,P.extends_motion he hδ hs⟩

end

/-! ## Uniqueness and the degree formula for extensions of a spherical field -/

open Module Function Submodule
variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L]
    [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ} {w : Valuation L Γ}

section
variable {I : Type*} [Fintype I]

theorem top_splits {t : I → Valuation L Γ} (h : Over v t) (ho : Surjective v)
    (hi : Injective t) : Splits t (⊤ : Submodule K L) := by
  intro i x hx
  obtain ⟨b,_,hb,hb'⟩ := separate h ho hi i Finset.univ
  have hn : b ≠ 0 := (t i).ne_zero_iff.mp (hb.trans_ne one_ne_zero)
  have hc : t i (x.val / b) ≤ 1 := by rw [map_div₀,hb,div_one]; exact hx i
  obtain ⟨z,hz,he,_⟩ := bounded_lift h ho (x.val / b)
  refine ⟨⟨z*b,mem_top⟩,?_,fun j hj => ?_⟩
  · have he' := he i hc
    rw [show x.val/b-z = (x.val-z*b)/b from by rw [sub_div, mul_div_cancel_right₀ _ hn],
      map_div₀,hb,div_one] at he'
    exact he'
  · change t j (z*b) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hz _)).trans_lt (hb' j (Finset.mem_univ _) hj.symm)

variable [FiniteDimensional K L]

theorem unique_extension {t : Valuation L Γ} (hs : Spherical v) (ho : Surjective v)
    (hw : ∀ a, w (algebraMap K L a) = v a) (ht : ∀ a, t (algebraMap K L a) = v a) :
    w = t := by
  classical
  by_contra hn
  let f : Bool → Valuation L Γ := fun b => if b then w else t
  have hf : Over v f := fun b => by cases b; exact ht; exact hw
  have hi : Injective f := by
    intro a b
    cases a <;> cases b <;> simp [f,hn,Ne.symm hn]
  have hp : ProductTest f (⊤ : Submodule K L) := by
    intro i x hx _
    obtain ⟨z,hz,he,_⟩ := bounded_lift hf ho x.val
    exact ⟨⟨z,mem_top⟩,hz,he i hx.le⟩
  have hsub := unique_place hf ho hs top_ne_bot (top_splits hf ho hi) hp
  exact Bool.false_ne_true (hsub.elim _ _)

variable {k l : Type*} [Field k] [Field l] [Algebra k l]
    {r : Reduction v k} {s : Reduction w l}

def Prolongation.sole (P : Prolongation r s) :
    Places v (fun _ : Unit => w) k (fun _ => l) :=
  ⟨fun _ => P.over,r,fun _ => s,fun a ha _ => P.restrict a ha⟩

theorem Prolongation.finite (P : Prolongation r s) (ho : Surjective v) :
    FiniteDimensional k l :=
  P.sole.finite ho (fun _ _ _ => Subsingleton.elim _ _)

theorem Prolongation.degree (P : Prolongation r s) (hs : Spherical v) (ho : Surjective v) :
    finrank k l = finrank K L := by
  let _ := P.finite ho
  have h : P.sole.InSpace (⊤ : Submodule K L) (fun _ => ⊤) := fun _ _ _ => mem_top
  apply le_antisymm
  · simpa using P.sole.sum_le ho (fun _ _ _ => Subsingleton.elim _ _)
  · simpa using h.comparison ho hs

end

/-! ## Spherical completeness passes to finite extensions -/

theorem Coordinates.bound {V : Submodule K L} {A : Type*} {label : A → Unit}
    (C : Coordinates v (fun _ : Unit => w) V label) (x : V) (r : Γ)
    (h : ∀ a, v (C.f x a) ≤ r) : w x.val ≤ r := by
  by_cases hn : r = 0
  · have hx : C.f x = 0 := funext fun a => v.zero_iff.mp
      (le_antisymm ((h a).trans_eq hn) zero_le)
    rw [C.injective (hx.trans (map_zero C.f).symm),coe_zero,map_zero]
    exact zero_le
  obtain ⟨c,hc⟩ := C.onto r
  have hh (a) : v (C.f (c⁻¹ • x) a) ≤ 1 := by
    rw [map_smul,Pi.smul_apply,smul_eq_mul,map_mul,map_inv₀,hc,inv_mul_le_iff₀
      (pos_of_ne_zero hn),mul_one]
    exact h _
  have ht := C.of_low _ hh ()
  rw [coe_smul,C.over.smul (),map_inv₀,hc,inv_mul_le_iff₀ (pos_of_ne_zero hn),mul_one] at ht
  exact ht

theorem spherical_finite [FiniteDimensional K L] (hs : Spherical v) (ho : Surjective v)
    (hw : ∀ b, w (algebraMap K L b) = v b) : Spherical w := by
  have ht : Over v (fun _ : Unit => w) := fun _ => hw
  let V := (⊤ : Submodule K L)
  obtain ⟨l,⟨C⟩⟩ := coordinates_of_split (V := V) ht ho hs
    (top_splits ht ho (fun _ _ _ => Subsingleton.elim _ _))
  intro s h
  let x (i : s) : V := ⟨i.val.1,mem_top⟩
  let D (a : Fin (finrank K V)) := Set.range fun i : s => (C.f (x i) a,i.val.2)
  have hc (a) : ∃ y, ∀ i : s, v (y - C.f (x i) a) ≤ i.val.2 := by
    obtain ⟨y,hy⟩ := hs (D a) (by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      have he := C.small a (x i - x j)
      rw [map_sub,Pi.sub_apply] at he
      exact he.trans (h _ i.property _ j.property))
    exact ⟨y,fun i => hy _ ⟨i,rfl⟩⟩
  choose y hy using hc
  obtain ⟨z,hz⟩ := (C.bijective (Fintype.card_fin _).symm).surjective y
  refine ⟨z.val,fun b hb => ?_⟩
  apply C.bound (z - x ⟨b,hb⟩)
  intro a
  rw [map_sub,Pi.sub_apply,hz]
  exact hy a _

theorem root_finite (ho : Surjective v) (hr : RootClosed v)
    (hw : ∀ b, w (algebraMap K L b) = v b) : RootClosed w := by
  intro a n hn
  obtain ⟨b,hb⟩ := ho (w a)
  obtain ⟨c,hc⟩ := hr b n hn
  exact ⟨algebraMap K L c,by rw [hw,hc,hb]⟩

end AWC.Valued
