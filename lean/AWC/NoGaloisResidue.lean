module

public import AWC.FibreIndex

/-! # Tame special fibres are incompatible with the generic p-ramification -/

@[expose] public section
noncomputable section
namespace AWC.Curve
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
end AWC.Curve
