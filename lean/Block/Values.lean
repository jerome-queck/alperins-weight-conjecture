module

public import Block.Tally

/-! # Summing an invariant weight over its level sets -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open scoped Classical
universe u
variable {R X : Type*} [CommRing R] [Finite X] {n : ℕ}

theorem tally_dvd (P : X → Prop) (v : X → R)
    (h : ∀ y : R, n ∣ Nat.card {x // P x ∧ v x = y}) :
    (n : R) ∣ tally (fun x : Subtype P => v x.val) := by
  let _ := Fintype.ofFinite X
  rw [tally_subtype,tally_sum,← Finset.sum_filter]
  let S := Finset.univ.filter P
  rw [← Finset.sum_fiberwise_of_maps_to (g:=v) (s:=S) (t:=S.image v)
    (fun i hi => Finset.mem_image_of_mem _ hi)]
  apply Finset.dvd_sum
  intro y _
  rw [Finset.sum_congr rfl (g:=fun _ => y) (fun i hi => (Finset.mem_filter.mp hi).2),
    Finset.sum_const,nsmul_eq_mul]
  apply dvd_mul_of_dvd_left
  have hy := h y
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hy
  unfold S
  rw [Finset.filter_filter]
  exact Nat.cast_dvd_cast hy

end AWC.Block.Marked
