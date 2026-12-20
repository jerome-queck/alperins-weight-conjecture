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
    {ρ : B.toAffine.FunctionField ≃+* B.toAffine.FunctionField} {β : K ≃+* K} {δ : S ≃+* S}
    (hext : Extends τ σ) (hσ : Extends σ β) (hρ : Extends ρ δ)
    (hlift : Lifts r σ ρ) (hfin : IsOfFinOrder ρ)
    (hcyc : Cycles hσ (labels (place ∘ P)) m)
    (hper : ∀ V : Place S B.toAffine.FunctionField, ∀ i : ℕ, FixesPlace (ρ^i) V → m ∣ i * V.degree)
    (hm : 2*(4+h)*finrank A.toAffine.FunctionField Y < m) : False := by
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
    ((H.erase (he j)).carries g) hext hσ hρ hlift hfin hcyc hper ?_
  change 2*(2*finrank S⟮B.toAffine.genericX⟯ B.toAffine.FunctionField+h)*
    finrank A.toAffine.FunctionField Y < m
  rw [x_degree];exact hm

end

/-! ## Turning a cyclic list of places into a period condition on its support -/

section
open WeierstrassCurve AWC.Valued AWC.Curve TauCeti
open scoped WeierstrassCurve
variable {κ T : Type} [Field κ] [Field T] [Algebra κ T]
    [DecidableEq κ] [DecidableEq T] {W : WeierstrassCurve κ} [W.IsElliptic]
    {n : ℕ} {δ : Gal(T/κ)} {P : W.toAffine.Point}

open Function
variable {S E : Type} [Field S] [Field E] [Algebra S E]
    {σ : S ≃+* S} {ρ : E ≃+* E} {j m : ℕ}

theorem periodic_mod {X : Type*} {f : ℕ → X} (hp : ∀ i, f (i+n) = f i) (i : ℕ) :
    f (i%n) = f i := by
  have h (a k : ℕ) : f (a+n*k) = f a := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ,← add_assoc,hp,ih]
  exact (h (i%n) (i/n)).symm.trans (congrArg _ (Nat.mod_add_div i n))

theorem place_cycles (he : Extends ρ σ) (hn : 0 < n) (f : ℕ → Place S E)
    (hp : ∀ i, f (i+n) = f i) (hi : Injective fun i : Fin n => f i.val)
    (hs : ∀ i, Place.equivOfRingEquiv σ ρ he (f i) = f (i+j))
    (hm : ∀ i, n ∣ j*i → m ∣ i) :
    Cycles he (labels (fun i : Fin n => f i.val)) m := by
  have hv (a i : ℕ) (x : E) : (f (a+j*i)).valuation ((ρ^i) x) = (f a).valuation x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc,← hs,Place.valuation_equivOfRingEquiv,pow_succ',
        RingAut.mul_apply,ρ.symm_apply_apply,ih]
  constructor
  · intro V hV
    obtain ⟨a,rfl⟩ := mem_labels.mp hV
    rw [hs,mem_labels]
    exact ⟨⟨_,Nat.mod_lt _ hn⟩,periodic_mod hp _⟩
  intro V hV i he'
  obtain ⟨a,rfl⟩ := mem_labels.mp hV
  have eq : f (a.val+j*i) = f a.val := by
    ext z
    obtain ⟨x,rfl⟩ := (ρ^i).surjective z
    rw [hv,he']
  have hf : (⟨_,Nat.mod_lt (a.val+j*i) hn⟩ : Fin n) = a := hi ((periodic_mod hp _).trans eq)
  have h : a.val + j*i ≡ a.val + 0 [MOD n] := by
    rw [Nat.ModEq,add_zero,Nat.mod_eq_of_lt a.isLt]
    exact congrArg Fin.val hf
  exact hm _ (Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' _ h))

omit [W.IsElliptic] in
theorem mark_add (P : W.toAffine.Point) (δ : Gal(T/κ)) (Q : (W⁄T).toAffine.Point) (i j : ℕ) :
    act (δ^j) (mark P δ Q i) + base T (j • P) = mark P δ Q (i+j) := by
  rw [mark,mark,map_add,map_nsmul,act_base,map_nsmul,add_assoc,← add_nsmul,← act_mul,
    ← pow_add,add_comm j i]

theorem cycles_by_shift (δ : Gal(T/κ)) (P : W.toAffine.Point)
    (hn : 0 < n) (f : ℕ → (W⁄T).toAffine.Point)
    (hp : ∀ i, f (i+n) = f i) (hi : Injective fun i : Fin n => f i.val)
    (hs : ∀ i, act δ (f i) + base T P = f (i+j))
    (hm : ∀ i, n ∣ j*i → m ∣ i) :
    Cycles (shift_over δ P) (labels (fun i : Fin n => place (f i.val))) m :=
  place_cycles _ hn (fun i => place (f i)) (fun i => congrArg _ (hp i))
    (place_inj.comp hi) (fun i => (shift_place _ _ _).trans (congrArg _ (hs i))) hm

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
def labelLoss (p b d : ℕ) := b - 1 + Nat.log p (2*d)

theorem exponent_bound (hd' : 0 < d) (hb : ¬ p^b ∣ j*e) (hd : p^a ∣ e*2*d) :
    a ≤ labelLoss p b d := by
  unfold labelLoss
  by_contra! h
  have hv : p^(b-1+(Nat.log p (2*d)+1)) ∣ j*e*(2*d) := by
    rw [mul_assoc j,← mul_assoc e]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p (by omega)).trans hd) _
  exact (Nat.lt_pow_succ_log_self hp.out.one_lt _).not_ge
    (Nat.le_of_dvd (by omega) (cancel_powers hb hv))

structure Room (p b d n : ℕ) : Prop where
  enough : labelLoss p b d < n
  periods : ∃ z : ℕ, n = p^(b-1+z) ∧ 2*(4+labelLoss p b d)*d < p^z

/-- A common exponent bound for all degrees at most d. -/
def threshold (p b d : ℕ) : ℕ :=
  let h := labelLoss p b d
  b - 1 + Nat.log p (max h (2*(4+h)*d)) + 1

theorem room {s : ℕ} (h : threshold p b d ≤ s) : Room p b d (p^s) := by
  let l := labelLoss p b d
  change b - 1 + Nat.log p (max l (2*(4+l)*d)) + 1 ≤ s at h
  have he : b - 1 + (s-(b-1)) = s := by omega
  have hz : max l (2*(4+l)*d) < p^(s-(b-1)) := Nat.lt_pow_of_log_lt hp.out.one_lt (by omega)
  refine ⟨?_,s-(b-1),by rw [he],(le_max_right _ _).trans_lt hz⟩
  exact ((le_max_left _ _).trans_lt hz).trans_le
    (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le _ _))

end AWC.Ell
