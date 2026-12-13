module

public import AWC.ColumnChange
public import AWC.PoleArithmetic

/-! # Additivity of the gains from distinct marked points -/

@[expose] public section
noncomputable section
namespace AWC.Curve
open Module Submodule Function
variable {S k L I T : Type*} [Field S] [Field k] [Field L] [Algebra S L] [Algebra k L]

namespace PoleData
variable {P : Power S k L} [Fintype T] (C : PoleData P I T)
  [FiniteDimensional S C.B] [∀ i t, FiniteDimensional S (C.D i t)]
  {Z : Submodule k L} [FiniteDimensional k Z]

omit [∀ i t, FiniteDimensional S (C.D i t)] in
theorem main_dim (o : I) : finrank k (C.main o) = Fintype.card T * finrank S C.B := by
  rw [main,Power.space_dim (C.ind o)]
  simp

omit [FiniteDimensional S C.B] in
theorem extra_dim (g : I → T → ℕ) (h : ∀ i t, finrank S (C.D i t) = finrank S C.B + g i t)
    (i : I) : finrank k (C.extra i) = Fintype.card T * finrank S C.B + ∑ t, g i t := by
  rw [extra,Power.space_dim (C.ind i)]
  simp [h,Finset.sum_add_distrib]

theorem total_dim (o : I) (s : Finset I) (g : I → T → ℕ)
    (h : ∀ i t, finrank S (C.D i t) = finrank S C.B + g i t)
    (hz : ∀ i, C.extra i ≤ Z) :
    finrank k (C.total o s) = Fintype.card T * finrank S C.B + ∑ i ∈ s, ∑ t, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [total,Finset.sup_empty,sup_bot_eq,C.main_dim,Finset.sum_empty,add_zero]
  | @insert i s hi ih =>
    let _ := Submodule.finiteDimensional_of_le (hz i)
    let _ := Submodule.finiteDimensional_of_le (C.total_le o s hz)
    have hm := Submodule.finrank_sup_add_finrank_inf_eq (C.extra i) (C.total o s)
    have he : C.total o (insert i s) = C.extra i ⊔ C.total o s := by
      rw [total,Finset.sup_insert,total,sup_left_comm]
    rw [C.overlap o i hi, C.main_dim, C.extra_dim g h, ih] at hm
    rw [he,Finset.sum_insert hi]
    omega

theorem total_bound [Fintype I] (o : I) (g : I → T → ℕ)
    (h : ∀ i t, finrank S (C.D i t) = finrank S C.B + g i t)
    (hz : ∀ i, C.extra i ≤ Z) :
    Fintype.card T * finrank S C.B + ∑ i, ∑ t, g i t ≤ finrank k Z := by
  rw [← C.total_dim o _ g h hz]
  exact Submodule.finrank_mono (C.total_le o _ hz)

end PoleData

theorem inseparable_bound [Fintype I] [Nonempty I] {P : Power S k L} {Q : ℕ}
    {J : Type*} [Fintype J] [Nonempty J] (C : PoleData P I (J × Fin Q))
    [FiniteDimensional S C.B] [∀ i t, FiniteDimensional S (C.D i t)]
    {d N D : ℕ} (r f : I → ℕ) (hq : Q ≠ 0) (hr : ∀ i, r i ∣ Q)
    (hf : ∀ i, r i * f i = d)
    (ν : ℤ) (hB : 2*(finrank S C.B : ℤ) + ν = 2*N*D*d)
    (hD : ∀ i t, finrank S (C.D i t) = finrank S C.B + (t.2.val*r i/Q)*f i)
    {Z : Submodule k L} [FiniteDimensional k Z]
    (hz : ∀ i, C.extra i ≤ Z) (hZ : finrank k Z ≤ Fintype.card J*d * ((N+1)*Q*D)) :
    (∑ i, ((d-f i : ℕ) : ℤ)) ≤ ν + 2*D*d := by
  have h := (C.total_bound (Classical.arbitrary I) _ hD hz).trans hZ
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_const,
    Finset.card_univ,smul_eq_mul,← Finset.mul_sum,mul_assoc] at h
  apply genus_bound r f hq (Fintype.card_pos (α := J)).ne' hr hf ν hB
  simpa only [mul_add,mul_assoc,Finset.sum_range] using h

end AWC.Curve
