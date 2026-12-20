-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.RRTarget
public import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable
public import TauCeti.FieldTheory.FunctionField.Different.Hurwitz

/-! # Ramification and the degrees of the lifts of rational places -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]

section
variable {I : Type*} [FiniteDimensional S C] [FiniteDimensional E L]
    {x : Eˣ} {c : I → S}

omit [FiniteDimensional S C] in
def above (x : Eˣ) (c : I → S) (P : I → Place C L)
    (hi : Function.Injective P)
    (ho : ∀ i, 0 < (Place.restrict S E (P i)).ord (localCoord (x:E) c i)) :
    Marks C (liftUnit L x) c where
  P := P
  distinct := hi
  r i := Place.ramificationIdx E (P i)
  pos _ := Place.ramificationIdx_pos E _
  ord i := by
    have h : localCoord (liftUnit L x : L) c i = algebraMap E L (localCoord (x:E) c i) := by
      rw [localCoord,localCoord,map_sub,← IsScalarTower.algebraMap_apply]; rfl
    rw [h,Place.ord_algebraMap_restrict S E]
    have hh := ho i
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (show (1:ℤ) ≤ (Place.restrict S E (P i)).ord (localCoord (x:E) c i) by omega)
      (Int.natCast_nonneg (Place.ramificationIdx E (P i)))

theorem above_ef [IsPurelyInseparable E L] (hE : IsFunctionField S E)
    (P : Place C L) (hp : (Place.restrict S E P).degree = 1) :
    Place.ramificationIdx E P * Marks.f S P = finrank E L := by
  rw [Marks.f,Place.finrank_mul_degree_eq_relativeDegree_mul_degree_restrict S E P,
    hp,mul_one,Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable S E hE]

theorem extend_estimate [Fintype I] (T : Finset I) {h d : ℕ} (ht : Fintype.card I - T.card ≤ h)
    (f : I → ℕ) {ν : ℤ} (he : (∑ i : T, ((d-f i.val : ℕ) : ℤ)) ≤ ν) :
    (∑ i, ((d-f i : ℕ) : ℤ)) ≤ ν + h*d := by
  classical
  let g := fun i => ((d-f i : ℕ) : ℤ)
  have h₁ : T.sum g ≤ ν := by rw [Finset.sum_subtype T (fun i => Iff.rfl) g]; exact he
  have h₂ : Tᶜ.sum g ≤ h*d := by
    have hn := Finset.sum_le_card_nsmul (Tᶜ) g (d : ℤ) (fun i _ => by dsimp [g]; omega)
    rw [Finset.card_compl,nsmul_eq_mul] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (Int.natCast_nonneg d))
  rw [← Finset.sum_add_sum_compl T g]
  exact add_le_add h₁ h₂

/-! ## Purely inseparable genus estimate at independent marks -/

section
open IntermediateField
variable [Fintype I] {p s : ℕ} [ExpChar S p] [ExpChar L p]
    [IsPurelyInseparable E L]

theorem independent_bound [Nonempty I]
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hx : Transcendental S (x:E))
    (hsep : ∀ y : E, IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y))
    (hq : finrank E L = p^s) [FiniteDimensional (iterateFrobenius S p s).fieldRange S]
    (P : I → Place C L) (hi : Function.Injective P)
    (ho : ∀ i, 0 < (Place.restrict S E (P i)).ord (localCoord (x:E) c i))
    (hp : ∀ i, (Place.restrict S E (P i)).degree = 1)
    (hd : finrank (iterateFrobenius L p s).fieldRange (shifts p s (algebraMap E L x) c) =
      (p^s)^Fintype.card I) :
    (∑ i, ((finrank E L - Marks.f S (P i) : ℕ) : ℤ)) ≤
      nu S C L + 2 * finrank S⟮(x:E)⟯ E * finrank E L := by
  have hf : IsFunctionField S L := hE.finite_extension
  obtain ⟨m,n,⟨A⟩,hne,ha⟩ := coordinates (p := p) (s := s) hf _ c hsep hd
  let _ := hE.finiteDimensional_adjoin hx
  let M := above x c P hi ho
  have hdeg (i : I) : M.r i * Marks.f S (M.P i) = finrank E L := above_ef hE _ (hp i)
  exact M.bound A hE hL he hl hg hq hdeg ha finrank_pos (Divisor.degree_poles hE x hx)

end

/-!
## A single-step genus estimate for purely inseparable covers

Let E/S have positive genus, with a separating coordinate x. The n rational
marks have coordinates cᵢ. Over a perfect ground field K suppose x and the
cᵢ generate a field over which the intermediate field F is separable. Assume
[L : F] has p-part at most p^h, n > h, and S has p-rank n. Then in L/E the
total contribution of the marked ramification is bounded by minus twice the
Euler characteristic plus (2 deg x + h) [L : E]. The constants of L can grow.

The proof counts functions in just one Frobenius step of exponent [L : E].
-/

open IntermediateField
variable [Fintype I] {p s : ℕ} [Fact p.Prime] [ExpChar S p] [ExpChar L p]
    [IsPurelyInseparable E L]

theorem inseparable_genus {K F : Type*} [Field K] [Field F] [Algebra K L] [Algebra F L]
    [ExpChar K p] [PerfectRing K p] {h : ℕ}
    (hE : IsFunctionField S E) (hL : IsFunctionField C L)
    (he : IsIntegrallyClosedIn S E) (hl : IsIntegrallyClosedIn C L) (hg : 1 ≤ genus S E)
    (hx : Transcendental S (x:E))
    (hsep : ∀ y : E, IsSeparable S⟮algebraMap E L x⟯ (algebraMap E L y))
    (hs : ∀ a, powerDegree S p a = (p^a)^Fintype.card I)
    (hlabels : ∀ y : F, IsSeparable (markedField K (algebraMap E L x) c) (algebraMap F L y))
    (hd : ∀ j : ℕ, p^j ∣ finrank F L → j ≤ h) (hn : h < Fintype.card I)
    (P : I → Place C L) (hi : Function.Injective P)
    (ho : ∀ i, 0 < (Place.restrict S E (P i)).ord (localCoord (x:E) c i))
    (hp : ∀ i, (Place.restrict S E (P i)).degree = 1) :
    (∑ i, ((finrank E L - Marks.f S (P i) : ℕ) : ℤ)) ≤
      nu S C L + (2 * finrank S⟮(x:E)⟯ E + h)*finrank E L := by
  let _ := (algebraMap E L).expChar (algebraMap E L).injective p
  obtain ⟨a,hq⟩ := IsPurelyInseparable.finrank_eq_pow E L p
  have hf : IsFunctionField S L := hE.finite_extension
  obtain ⟨T,ht,hr⟩ := select_labels (algebraMap E L x) c hf (hs a) hlabels hd
  have hT : Nonempty T := Fintype.card_pos_iff.mp (by rw [Fintype.card_coe]; omega)
  let _ : FiniteDimensional (iterateFrobenius S p a).fieldRange S :=
    Module.finite_of_finrank_pos (show 0 < powerDegree S p a from by
      rw [hs]; exact pow_pos (pow_pos (expChar_pos L p) a) _)
  have hm := independent_bound (c := fun i : T => c i.val)
    hE hL he hl hg hx hsep hq (fun i : T => P i.val) (hi.comp Subtype.val_injective)
    (fun i => ho i.val) (fun i => hp i.val) hr
  rw [add_mul,← add_assoc]
  exact extend_estimate T ht (fun i => Marks.f S (P i)) hm

end

/-! ## The reduced inverse image of a set of places -/

open WeilDivisor
variable [FiniteDimensional E L]

def fibre (C L : Type*) [Field C] [Field L] [Algebra S C] [Algebra C L]
    [Algebra S L] [Algebra E L] [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] (A : Finset (Place S E)) : Finset (Place C L) :=
  (Divisor.conorm C L (ofFinset A)).support

theorem mem_fibre {A : Finset (Place S E)} {Q : Place C L} :
    Q ∈ fibre C L A ↔ Place.restrict S E Q ∈ A := by
  rw [fibre,Divisor.mem_support_conorm_iff C L,support_ofFinset]

def reducedDegree (S : Type*) [Field S] [Algebra S C] (A : Finset (Place C L)) : ℤ :=
  finrank S C * Divisor.degree (ofFinset A)

omit [Algebra S L] [IsScalarTower S C L] in
theorem reducedDegree_sum (A : Finset (Place C L)) :
    reducedDegree S A = ∑ P ∈ A, ((Marks.f S P : ℕ) : ℤ) := by
  rw [reducedDegree,ofFinset_eq_sum,map_sum,Finset.mul_sum]
  simp only [Marks.f,Nat.cast_mul,Divisor.degree_ofPoint]

theorem reducedDegree_self (A : Finset (Place S E)) :
    reducedDegree S A = Divisor.degree (ofFinset A) := by
  rw [reducedDegree,Module.finrank_self,Nat.cast_one,one_mul]

def labels {I : Type*} [Fintype I] (P : I → Place S E) : Finset (Place S E) := by
  classical
  exact Finset.univ.image P

theorem mem_labels {I : Type*} [Fintype I] {P : I → Place S E} {Q : Place S E} :
    Q ∈ labels P ↔ ∃ i, P i = Q := by
  classical
  simp [labels]

theorem labels_degree {I : Type*} [Fintype I] {P : I → Place S E} (hi : Function.Injective P)
    (hp : ∀ i, (P i).degree = 1) : Divisor.degree (ofFinset (labels P)) = Fintype.card I := by
  classical
  rw [ofFinset_eq_sum,map_sum,labels,Finset.sum_image hi.injOn]
  simp [hp]

theorem degree_eq_of_le {A B : Divisor C L} (hL : IsFunctionField C L)
    (hle : A ≤ B) (he : Divisor.degree A = Divisor.degree B) : A = B := by
  have h := (Divisor.degree_eq_zero_iff hL (sub_nonneg.mpr hle)).mp (by rw [map_sub,he,sub_self])
  exact (sub_eq_zero.mp h).symm

end AWC.Curve
