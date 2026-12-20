-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.CurveCoordinates
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Factorization.Basic

/-! # The genus-one obstruction specialized to Weierstrass models -/

@[expose] public section
noncomputable section
namespace AWC.Ell

section
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti TauCeti.AlgebraicGeometry
open Module IntermediateField
open scoped WeierstrassCurve
variable {K S Γ : Type} [Field K] [Field S] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {q : Reduction v S}
    {A : WeierstrassCurve K} {B : WeierstrassCurve S} [A.IsElliptic] [B.IsElliptic]
    {u : Valuation A.toAffine.FunctionField Γ}
    {r : Reduction u B.toAffine.FunctionField}

structure Branches {F D : Type} [Field F] [Field D] [Algebra F D]
    (p : ℕ) (Y : Type) [Field Y] [Algebra F Y] [Algebra D Y] [IsScalarTower F D Y]
    [FiniteDimensional D Y] (M : Finset (Place F D)) : Prop where
  outside : ∀ V : Place F Y, Place.restrict F D V ∉ M → Place.ramificationIdx D V = 1
  inside : ∀ V : Place F Y, Place.restrict F D V ∈ M → p ∣ Place.ramificationIdx D V

variable {Y : Type} [Field Y] [Algebra K Y] [Algebra A.toAffine.FunctionField Y]
    [IsScalarTower K A.toAffine.FunctionField Y] [FiniteDimensional A.toAffine.FunctionField Y]
    [IsGalois A.toAffine.FunctionField Y] [DecidableEq K] [DecidableEq S]
    {κ : Type} [Field κ] [Algebra κ B.toAffine.FunctionField]
    {p h n m : ℕ} [Fact p.Prime] [CharP S p] [ExpChar κ p] [PerfectRing κ p]
    {c : Fin n → S} {P : Fin n → A.toAffine.Point} {Q : Fin n → B.toAffine.Point}

set_option maxHeartbeats 800000 in
theorem Gauss.obstruction (g : Gauss q A B r) (hv : Complete v) (s : Special q A B)
    (hc : CoreFree p Gal(Y/A.toAffine.FunctionField)) (hy : IsIntegrallyClosedIn K Y)
    (hs : ∀ b, powerDegree S p b = (p^b)^n)
    (hd : LabelBound κ B.toAffine.genericX c p h (finrank A.toAffine.FunctionField Y))
    (hn : h < n) (hi : Function.Injective Q) (hq : ∀ i, Q i ≠ 0)
    (hx : ∀ i, (Q i).xCoord = c i) (he : ∀ i, s.hom (P i) = Q i)
    (ha : Branches p Y (labels (place ∘ P)))
    {τ : Y ≃+* Y} {σ : A.toAffine.FunctionField ≃+* A.toAffine.FunctionField}
    {ρ : B.toAffine.FunctionField ≃+* B.toAffine.FunctionField} {δ : S ≃+* S}
    (hext : Extends τ σ) (hρ : Extends ρ δ)
    (hlift : Lifts r σ ρ) (hfin : IsOfFinOrder ρ)
    (hmn : m ∣ n)
    (hstable : ∀ V ∈ labels (place ∘ Q), Place.equivOfRingEquiv δ ρ hρ V ∈ labels (place ∘ Q))
    (hper : ∀ V : Place S B.toAffine.FunctionField, ∀ i : ℕ, FixesPlace (ρ^i) V → m ∣ i * V.degree)
    (hm : (4+h)*finrank A.toAffine.FunctionField Y < m) : False := by
  let _ := hv.char
  have _ : Algebra.IsSeparable S⟮(xUnit B : B.toAffine.FunctionField)⟯ B.toAffine.FunctionField :=
    Affine.isSeparable_adjoin_genericX B.toAffine
  let j : Fin n := ⟨h,hn⟩
  have hit : Function.Injective P := fun i k e => hi (by rw [← he,← he,e])
  have H := Matches.labels he hq
  have H' := Matches.single (he j) (hq j)
  refine (g.frame hv s).no_lift (κ:=κ) (x:=xUnit B) (c:=c) hc hy
    B.toAffine.isIntegrallyClosedIn_functionField B.toAffine.genus_functionField
    B.toAffine.transcendental_genericX (by simpa using hs) hd (by simpa using hn)
    (place ∘ Q) (place_inj.comp hi) (fun i => x_order (hq i) (hx i)) (fun i => degree_place _)
    A.toAffine.isIntegrallyClosedIn_functionField A.toAffine.genus_functionField
    (place ∘ P) (place_inj.comp hit) (fun i => degree_place _) ha.outside
    (H.carries g) j (fun V e => ha.inside _ (mem_labels.mpr ⟨j,e.symm⟩)) (H'.carries g)
    ((H.erase (he j)).carries g) hext hρ hlift hfin (by simpa using hmn) hstable hper ?_
  change (2*finrank S⟮B.toAffine.genericX⟯ B.toAffine.FunctionField+h)*
    finrank A.toAffine.FunctionField Y < m
  rw [x_degree];exact hm

end

/-! ## Translation preserves the set of marked places -/

section
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open scoped WeierstrassCurve
variable {κ T : Type} [Field κ] [Field T] [Algebra κ T]
    [DecidableEq κ] [DecidableEq T] {W : WeierstrassCurve κ} [W.IsElliptic]
    {n : ℕ} {δ : Gal(T/κ)} {P : W.toAffine.Point}

variable {j : ℕ}

theorem periodic_mod {X : Type*} {f : ℕ → X} (hp : ∀ i, f (i+n) = f i) (i : ℕ) :
    f (i%n) = f i := by
  have h (a k : ℕ) : f (a+n*k) = f a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← add_assoc,hp,ih]
  exact (h (i%n) (i/n)).symm.trans (congrArg _ (Nat.mod_add_div i n))

omit [W.IsElliptic] in
theorem mark_add (P : W.toAffine.Point) (δ : Gal(T/κ)) (Q : (W⁄T).toAffine.Point) (i j : ℕ) :
    act (δ^j) (mark P δ Q i) + base T (j • P) = mark P δ Q (i+j) := by
  rw [mark,mark,map_add,map_nsmul,act_base,map_nsmul,add_assoc,← add_nsmul,← act_mul,
    ← pow_add,add_comm j i]

theorem stable_by_shift (δ : Gal(T/κ)) (P : W.toAffine.Point)
    (hn : 0 < n) (f : ℕ → (W⁄T).toAffine.Point) (hp : ∀ i, f (i+n) = f i)
    (hs : ∀ i, act δ (f i) + base T P = f (i+j)) :
    ∀ V ∈ labels (fun i : Fin n => place (f i.val)),
      Place.equivOfRingEquiv _ _ (shift_over δ P) V ∈ labels (fun i : Fin n => place (f i.val)) := by
  intro V hV
  obtain ⟨a,rfl⟩ := mem_labels.mp hV
  rw [shift_place,hs,mem_labels]
  exact ⟨⟨_,Nat.mod_lt _ hn⟩,congrArg place (periodic_mod hp _)⟩

end

/-! ## The loss from a finite extension of the constants and a shorter translation -/

variable {p a b c j d e n z : ℕ} [hp : Fact p.Prime]

theorem cancel_factor (ha : a ≠ 0) (hd : p^(a.factorization p + z) ∣ a*c) :
    p^z ∣ c := by
  by_cases hc : c = 0
  · simp [hc]
  rwa [hp.out.pow_dvd_iff_le_factorization (mul_ne_zero ha hc),
    Nat.factorization_mul ha hc,add_apply,add_le_add_iff_left,
    ← hp.out.pow_dvd_iff_le_factorization hc] at hd

theorem cancel_powers (hb : ¬ p^b ∣ a) (hd : p^(b-1+z) ∣ a*c) : p^z ∣ c := by
  have ha : a ≠ 0 := fun h => hb (h.symm ▸ dvd_zero _)
  rw [hp.out.pow_dvd_iff_le_factorization ha] at hb
  have hv : a.factorization p ≤ b-1 := by omega
  exact cancel_factor ha ((pow_dvd_pow p (Nat.add_le_add_right hv z)).trans hd)

/-- At most this many labels need be omitted in the genus estimate. -/
def labelLoss (p b d : ℕ) := b - 1 + d.factorization p

theorem exponent_bound (hd' : 0 < d) (hb : ¬ p^b ∣ j*e) (hd : p^a ∣ e*d) :
    a ≤ labelLoss p b d := by
  have he : e ≠ 0 := fun h => hb (by simp [h])
  have hv : e.factorization p < b :=
    lt_of_not_ge fun h => hb (dvd_mul_of_dvd_right ((hp.out.pow_dvd_iff_le_factorization he).mpr h) _)
  rw [hp.out.pow_dvd_iff_le_factorization (mul_ne_zero he hd'.ne'),
    Nat.factorization_mul he hd'.ne',add_apply] at hd
  unfold labelLoss
  omega

/-- A common exponent bound for every degree dividing d. -/
def threshold (p b d : ℕ) : ℕ :=
  b - 1 + Nat.log p ((4+labelLoss p b d)*d) + 1

theorem room {s : ℕ} (hd : 0 < d) (h : threshold p b d ≤ s) :
    labelLoss p b d < p^s ∧ ∃ z : ℕ, p^s = p^(b-1+z) ∧ (4+labelLoss p b d)*d < p^z := by
  let l := labelLoss p b d
  change b - 1 + Nat.log p ((4+l)*d) + 1 ≤ s at h
  have he : b - 1 + (s-(b-1)) = s := by omega
  have hz : (4+l)*d < p^(s-(b-1)) := Nat.lt_pow_of_log_lt hp.out.one_lt (by omega)
  refine ⟨?_,s-(b-1),by rw [he],hz⟩
  have hle : l ≤ (4+l)*d := (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ hd)
  exact (hle.trans_lt hz).trans_le (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le _ _))

omit hp in
theorem threshold_dvd (hd : 0 < d) (he : e ∣ d) : threshold p b e ≤ threshold p b d := by
  have hu := Nat.le_of_dvd hd he
  have hv : e.factorization p ≤ d.factorization p :=
    (Nat.factorization_le_iff_dvd (Nat.pos_of_dvd_of_pos he hd).ne' hd.ne').mpr he p
  unfold threshold labelLoss
  exact Nat.succ_le_succ (Nat.add_le_add_left (Nat.log_mono_right (Nat.mul_le_mul (by omega) hu)) _)

end AWC.Ell
