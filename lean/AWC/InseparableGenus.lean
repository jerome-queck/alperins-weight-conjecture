module

public import AWC.IndependentBound

/-!
# A single-step genus estimate for purely inseparable covers

Let E/S have positive genus, with a separating coordinate x. The n rational
marks have coordinates cᵢ. Over a perfect ground field K suppose x and the
cᵢ generate a field over which the intermediate field F is separable. Assume
[L : F] has p-part at most p^h, n > h, and S has p-rank n. Then in L/E the
total contribution of the marked ramification is bounded by minus twice the
Euler characteristic plus (2 deg x + h) [L : E]. The constants of L can grow.

The proof counts functions in just one Frobenius step of exponent [L : E].
-/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
variable {I : Type*} [FiniteDimensional S C] [FiniteDimensional E L]
    {x : Eˣ} {c : I → S}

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

end AWC.Curve
