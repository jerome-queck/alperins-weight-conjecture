-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.DegreeComparison
public import AWC.ScaleHurwitz
public import AWC.Inertia
public import AWC.Normalizer

/-! # Faithful specialization of the Galois action -/

@[expose] public section
noncomputable section
namespace AWC.Curve

/-!
## Bounding and eliminating the difference of Euler characteristics

Use only two section comparisons. No selection by relative ramification
indices is needed. Vanishing at all the marks gives the upper bound, and
the unmarked comparison gives nonnegativity.
-/

section
open Module TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open AWC.Valued
variable {K B Y S E C L Γ I : Type*}
    [Field K] [Field B] [Field Y] [Algebra K B] [Algebra K Y] [Algebra B Y]
    [IsScalarTower K B Y] [FiniteDimensional B Y]
    [Field S] [Field E] [Field C] [Field L]
    [Algebra S E] [Algebra S C] [Algebra C L] [Algebra S L] [Algebra E L]
    [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] [FiniteDimensional S C]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ} {w : I → Valuation Y Γ}

open Filter
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

namespace Specialization
variable (H : Specialization P r C D d)

include H

theorem gap_bound (hm : finrank B Y = Fintype.card I * finrank E L) (hb : Carries r D d A a)
    {n err : ℤ} (hg : markedNu K (fibre K Y A) = n*finrank B Y)
    (hs : n*finrank E L ≤ markedNu S (fibre C L a) + err*finrank E L) :
    nu K K Y - (Fintype.card I:ℤ)*nu S C L ≤ 2*err*finrank B Y := by
  have hv := H.constant_le hm hb
  have hh := mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg (Fintype.card I))
  rw [markedNu,hm,Nat.cast_mul] at hg
  rw [markedNu] at hh
  rw [hm,Nat.cast_mul]
  linarith only [hv,hg,hh]

theorem no_gap (hm : finrank B Y = Fintype.card I * finrank E L) (hb : Carries r D d A a)
    {n err index : ℤ} (hg : markedNu K (fibre K Y A) = n*finrank B Y)
    (hs : n*finrank E L ≤ markedNu S (fibre C L a) + err*finrank E L)
    (hi : index ∣ nu K K Y - (Fintype.card I:ℤ)*nu S C L)
    (hn : 2*err*finrank B Y < index) :
    (Fintype.card I:ℤ)*nu S C L = nu K K Y ∧ Subsingleton I := by
  have hu := H.nu_le hm
  have he := H.gap_bound hm hb hg hs
  have hz : (Fintype.card I:ℤ)*nu S C L = nu K K Y := by
    by_contra h
    exact (he.trans_lt hn).not_ge (Int.le_of_dvd (sub_pos.mpr (lt_of_le_of_ne hu h)) hi)
  exact ⟨hz,H.connected hm hz⟩

theorem fibre_le [Subsingleton I] (hm : finrank B Y = Fintype.card I * finrank E L)
    (he : (Fintype.card I : ℤ)*nu S C L = nu K K Y) (hb : Carries r D d A a) :
    reducedDegree S (fibre C L a) ≤ reducedDegree K (fibre K Y A) := by
  have hh := H.constant_le hm hb
  rw [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,fun _ => Subsingleton.elim _ _⟩,
    Nat.cast_one,one_mul] at he hh
  linarith only [hh,he]

end Specialization

end

/-! ## Recovering a Galois ramification index from a reduced fibre degree -/

section
open Module TauCeti TauCeti.AlgebraicGeometry
variable {C L : Type*} [Field C] [Field L] [Algebra C L]
variable {S : Type*} [Field S] [Algebra S C] [Algebra S L] [IsScalarTower S C L]
variable {E : Type*} [Field E] [Algebra S E] [Algebra E L] [IsScalarTower S E L]
open WeilDivisor
variable [FiniteDimensional E L]

theorem ramification_const [IsGalois E L] {P Q : Place C L}
    (h : Place.restrict S E P = Place.restrict S E Q) :
    Place.ramificationIdx E P = Place.ramificationIdx E Q := by
  have hm (R : Place C L) :
      Place.ramificationIdx E R = Place.ramificationIdx E (Place.restrict S L R) := by
    rw [Place.ramificationIdx_restrict_mul (k₁ := S) (F₁ := L),Place.ramificationIdx_self,one_mul]
  rw [hm P,hm Q]
  apply Place.ramificationIdx_eq_of_restrict_eq
  rw [Place.restrict_restrict,Place.restrict_restrict,h]

theorem conorm_fibre [IsGalois E L] {P : Place S E} {Q : Place C L}
    (h : Place.restrict S E Q = P) :
    Divisor.conorm C L (ofFinset {P}) = Place.ramificationIdx E Q •
      ofFinset (fibre C L {P}) := by
  classical
  apply WeilDivisor.ext
  intro R
  simp only [Divisor.coeff_conorm,coeff_ofFinset,coeff_nsmul,mem_fibre,
    Finset.mem_singleton]
  by_cases he : Place.restrict S E R = P
  · rw [ramification_const (he.trans h.symm)]
  · simp [he]

theorem index_mul_degree [FiniteDimensional S C] [IsGalois E L] (hE : IsFunctionField S E)
    {P : Place S E} {Q : Place C L} (hp : P.degree = 1) (h : Place.restrict S E Q = P) :
    (Place.ramificationIdx E Q : ℤ) * reducedDegree S (fibre C L {P}) = finrank E L := by
  have hh := Divisor.finrank_mul_degree_conorm C L hE (ofFinset {P})
  rw [conorm_fibre h,degree_scale] at hh
  have he : Divisor.degree (ofFinset {P}) = 1 := by
    rw [ofFinset_eq_sum,Finset.sum_singleton,Divisor.degree_ofPoint,hp,Nat.cast_one]
  rw [he,mul_one,mul_left_comm] at hh
  exact hh

def unmark (A : Finset (Place S E)) (P : Place S E) : Finset (Place S E) := by
  classical
  exact A.erase P

theorem split_fibre {P : Place S E} {A : Finset (Place S E)} (hp : P ∈ A) :
    reducedDegree S (fibre C L A) =
    reducedDegree S (fibre C L {P}) + reducedDegree S (fibre C L (unmark A P)) := by
  classical
  have h : ofFinset (fibre C L A) = ofFinset (fibre C L {P}) +
      ofFinset (fibre C L (unmark A P)) := by
    apply WeilDivisor.ext
    intro R
    simp only [coeff_add,coeff_ofFinset,mem_fibre,unmark,Finset.mem_erase,Finset.mem_singleton]
    by_cases he : Place.restrict S E R = P
    · simp [he,hp]
    · simp [he]
  rw [reducedDegree,h,Divisor.degree_add,mul_add]
  rfl

end

/-! ## Tame special fibres are incompatible with the generic p-ramification -/

open Module TauCeti TauCeti.AlgebraicGeometry WeilDivisor
open AWC.Valued
variable {K B Y S E C L Γ I : Type*}
    [Field K] [Field B] [Field Y] [Algebra K B] [Algebra K Y] [Algebra B Y]
    [IsScalarTower K B Y] [FiniteDimensional B Y]
    [Field S] [Field E] [Field C] [Field L]
    [Algebra S E] [Algebra S C] [Algebra C L] [Algebra S L] [Algebra E L]
    [IsScalarTower S C L] [IsScalarTower S E L]
    [FiniteDimensional E L] [FiniteDimensional S C]
    [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation K Γ} {u : Valuation B Γ} {w : I → Valuation Y Γ}

open Filter
variable [IsGalois B Y] [Fintype I] [Nonempty I]
    {P : Places v w S (fun _ => L)} {r : Reduction u E}
    {D : Divisor K B} {d : Divisor S E}
    {A : Finset (Place K B)} {a : Finset (Place S E)}

section
namespace Specialization
variable (H : Specialization P r C D d)

variable [Subsingleton I]
include H

theorem marked_equality [Algebra.IsSeparable E L]
    (hm : finrank B Y = Fintype.card I * finrank E L)
    (he : (Fintype.card I : ℤ)*nu S C L = nu K K Y)
    (hE : IsIntegrallyClosedIn S E) (hb : Carries r D d A a)
    (hg : markedNu K (fibre K Y A) = (finrank B Y : ℤ) * markedNu S a) :
    reducedDegree S (fibre C L a) = reducedDegree K (fibre K Y A) ∧
      markedNu S (fibre C L a) = (finrank E L : ℤ) * markedNu S a := by
  have hf := H.fibre_le hm he hb
  let _ := constant_separable (C := C) (L := L) hE
  have hx := marked_le H.hE H.hL hE H.hl a
  rw [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,fun _ => Subsingleton.elim _ _⟩,
    Nat.cast_one,one_mul] at he
  rw [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,fun _ => Subsingleton.elim _ _⟩,
    one_mul] at hm
  rw [hm] at hg
  unfold markedNu at hg hx ⊢
  constructor <;> linarith only [hf,hg,he,hx]

theorem not_galois {p : ℕ} [CharP S p]
    (hm : finrank B Y = Fintype.card I * finrank E L)
    (he : (Fintype.card I : ℤ)*nu S C L = nu K K Y)
    (hE : IsIntegrallyClosedIn S E) (hb : Carries r D d A a)
    (hg : markedNu K (fibre K Y A) = (finrank B Y : ℤ) * markedNu S a)
    {M : Place K B} {m : Place S E} (hM : M ∈ A) (hm' : m ∈ a)
    (hM₁ : M.degree = 1) (hm₁ : m.degree = 1)
    (hs : Carries r D d {M} {m}) (hc : Carries r D d (unmark A M) (unmark a m))
    (hp : ∀ Q : Place K Y, Place.restrict K B Q = M → p ∣ Place.ramificationIdx B Q) :
    ¬ IsGalois E L := by
  intro hgal
  let _ := constant_separable (C := C) (L := L) hE
  obtain ⟨hf,ht⟩ := H.marked_equality hm he hE hb hg
  have hs' := H.fibre_le hm he hs
  have hc' := H.fibre_le hm he hc
  rw [split_fibre hm',split_fibre hM] at hf
  have heq : reducedDegree S (fibre C L {m}) = reducedDegree K (fibre K Y {M}) :=
    by linarith only [hf,hs',hc']
  obtain ⟨Q,hQ⟩ := Place.restrict_surjective (k := K) (F := B) H.hY M
  obtain ⟨q,hq⟩ := Place.restrict_surjective (k := S) (F := E) H.hL m
  have htame := marked_tame H.hE H.hL hE H.hl a ht q (by exact (show Place.restrict S E q = m from hq).symm ▸ hm')
  have hi := index_mul_degree H.hE hm₁ hq
  have hI := index_mul_degree H.hB hM₁ hQ
  rw [Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary I,fun _ => Subsingleton.elim _ _⟩,
    one_mul] at hm
  rw [heq,← hm] at hi
  have hn : (finrank B Y : ℤ) ≠ 0 := by exact_mod_cast (finrank_pos (R := B) (M := Y)).ne'
  have hn' := (mul_ne_zero_iff.mp (hI.trans_ne hn)).2
  have hu : Place.ramificationIdx E q = Place.ramificationIdx B Q := by
    exact_mod_cast mul_right_cancel₀ hn' (hi.trans hI.symm)
  exact tame_prime (p := p) htame (hu.symm ▸ hp Q hQ)

end Specialization

end

/-! ## Equality of degrees and faithfulness on a single residue field -/

section
omit [FiniteDimensional B Y] [Algebra S E] [IsScalarTower S E L] [FiniteDimensional E L]
  [IsGalois B Y] [Fintype I]

def Compatible.on_base (h : Compatible P r) : Places u w E (fun _ => L) :=
  ⟨h.over,r,P.res,fun a ha i => h.restrict i a ha⟩

omit [Algebra K B] [IsScalarTower K B Y] [Nonempty I] in
theorem Compatible.prolong (h : Compatible P r) (i : I) : Prolongation r (P.res i) :=
  ⟨h.over i,h.restrict i⟩

theorem Compatible.onto (h : Compatible P r) (ho : Function.Surjective v) :
    Function.Surjective u := by
  let i := Classical.arbitrary I
  intro t
  obtain ⟨c,rfl⟩ := ho t
  exact ⟨algebraMap K B c,by rw [← h.over i,← IsScalarTower.algebraMap_apply,P.over i]⟩

omit [Algebra K B] [IsScalarTower K B Y] [Nonempty I] in
theorem Compatible.preserves [Subsingleton I] (h : Compatible P r) (i : I)
    (g : Gal(Y/B)) : Preserves (w i) g := by
  obtain ⟨j,hj⟩ := h.orbit i g
  rwa [Subsingleton.elim j i] at hj

end

namespace Specialization
variable (H : Specialization P r C D d)
include H

theorem degree_eq (hd : Function.Injective w) :
    finrank B Y = Fintype.card I * finrank E L :=
  le_antisymm H.degree_le (H.compat.on_base.sum_le (H.compat.onto H.onto) hd)

theorem galois [Subsingleton I] (hd : Function.Injective w)
    {p : ℕ} [Fact p.Prime] [CharP L p] (hc : CoreFree p Gal(Y/B)) :
    IsGalois E L := by
  let i := Classical.arbitrary I
  let f := (H.compat.prolong i).action (H.compat.preserves i)
  have hi : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp
    (hc _ inferInstance ((H.compat.prolong i).p_kernel _ (H.compat.onto H.onto)))
  have ht := Nat.card_le_card_of_injective f hi
  rw [IsGalois.card_aut_eq_finrank B Y,H.degree_eq hd,
    Fintype.card_eq_one_iff.mpr ⟨i,fun _ => Subsingleton.elim _ _⟩,one_mul] at ht
  apply IsGalois.of_card_aut_eq_finrank
  exact le_antisymm (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le) ht

end Specialization

end AWC.Curve
