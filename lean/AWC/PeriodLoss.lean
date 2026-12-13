module

public import AWC.EllipticObstruction
public import AWC.PlaceCycles

/-! # The loss from a finite extension of the constants and a shorter translation -/

@[expose] public section
noncomputable section
namespace AWC.Ell
variable {p a b c j d e n z : ℕ} [hp : Fact p.Prime]

theorem cancel_powers (hb : ¬ p^b ∣ a) (hd : p^(b+z) ∣ a*c) : p^z ∣ c := by
  induction b generalizing a with
  | zero => exact (hb (by simp)).elim
  | succ b ih =>
    by_cases hm : p ∣ a
    · obtain ⟨x,rfl⟩ := hm
      rw [Nat.succ_add,pow_succ',mul_assoc] at hd
      exact ih (a:=x) (fun h => hb (by rw [pow_succ'];exact Nat.mul_dvd_mul_left _ h))
        ((Nat.mul_dvd_mul_iff_left hp.out.pos).mp hd)
    apply ((hp.out.coprime_iff_not_dvd.mpr hm).pow_left z).dvd_of_dvd_mul_left
    exact (pow_dvd_pow p (by omega : z ≤ b+1+z)).trans hd

theorem exponent_bound (hd' : 0 < d) (hb : ¬ p^b ∣ j*e) (hd : p^a ∣ e*2*d) : a ≤ b+2*d := by
  by_contra! h
  have hv : p^(b+2*d) ∣ j*e*(2*d) := by
    rw [mul_assoc j,← mul_assoc e]
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p h.le).trans hd) _
  have he := cancel_powers hb hv
  exact (Nat.lt_pow_self hp.out.one_lt (n:=2*d)).not_ge (Nat.le_of_dvd (by omega) he)

structure Room (p b d n : ℕ) : Prop where
  enough : b+2*d < n
  periods : ∃ z : ℕ, n = p^(b+z) ∧ 2*(4+(b+2*d))*d < p^z

theorem room (p b d s : ℕ) [hp : Fact p.Prime] :
    ∃ a ≥ s, Room p b d (p^(a+1)) := by
  let z := s + (b+2*d) + 2*(4+(b+2*d))*d + 1
  have hz : z < p^z := Nat.lt_pow_self hp.out.one_lt
  have hl : p^z ≤ p^(b+z) := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨b+z-1,by unfold z; omega,?_⟩
  rw [Nat.sub_add_cancel (by unfold z; omega : 1 ≤ b+z)]
  exact ⟨lt_of_le_of_lt (by unfold z;omega) (hz.trans_le hl),z,rfl,
    lt_of_le_of_lt (by unfold z;omega) hz⟩

end AWC.Ell
