module

public import Block.MassChain

/-! # The weighted genus-one criterion for blockwise equality -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G R : Type u} [Group G] [Finite G] [CommRing R]

def Supported (p : ℕ) (d : R[G]) : Prop :=
  ∀ x : G, ¬ p ∣ orderOf x → d.coeff x = 0

def Decomposes (p b n : ℕ) (d : R[G]) [Fintype (Subgroup G)] : Prop :=
  ∃ w : Subgroup G → R,
    (∀ H : Subgroup G, moment n (cut H d) = ∑ J, if J ≤ H then w J else 0) ∧
    ∀ J : Subgroup G, CoreFree p J → (p : R)^b ∣ w J

/-- At arbitrarily large exponents the coefficients attached to images with trivial
normal p-core vanish to any specified p-adic precision. -/
def Criterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Type u) [Group G] [Finite G] [Fintype (Subgroup G)]
    (R : Type u) [CommRing R] [IsDomain R] [CharZero R] (d : R[G]),
    Central d → Supported p d → ∀ b j : ℕ, ∃ s ≥ j, Decomposes p b (p^s) d

variable [Fact p.Prime] [Fintype (Subgroup G)]

theorem Decomposes.cancel {b n : ℕ} {d : R[G]} (h : Decomposes p b n d) :
    let I := Ideal.span {(p : R)^b}
    Cancels p (fun _ H => Ideal.Quotient.mk I (moment n (cut H d))) := by
  let I := Ideal.span {(p : R)^b}
  let q := Ideal.Quotient.mk I
  obtain ⟨w,hw,hv⟩ := h
  apply (cancels_core (fun J => q (w J)) (p := p)
    (fun J hj => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hv J hj)))).congr
  intro P H _
  rw [hw,map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  by_cases hJ : J ≤ H
  · rw [ite_eq_left hJ,ite_eq_left hJ]
  rw [ite_eq_right hJ,ite_eq_right hJ,map_zero]

variable [Field k] [CharP k p] [IsAlgClosed k] {E : k[G]}

theorem cancel_lifted (c : Criterion.{u}) (he : Central E) (hi : IsIdempotentElem E) (m : ℕ) :
    Cancels p (reducedL (WittVector p k ⧸ Ideal.span {(p : WittVector p k)^(m+1)}) E) := by
  let _ := witt_charZero (p := p) (k := k)
  let I := Ideal.span {(p : WittVector p k)^(m+1)}
  obtain ⟨j,hj⟩ := uniform_trace p he hi
  obtain ⟨e,he',hd⟩ := c p G (WittVector p k) (lifted p E) (lifted_central he)
    (fun _ => lifted_support he hi) (m+1) (j+m)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le he'
  rw [Nat.add_assoc j] at hd
  apply (hd.cancel.sub (cancel_sections p (WittVector p k ⧸ I) he hi)).congr
  intro P H h
  have hq := Ideal.Quotient.eq (I := I) |>.mpr (Ideal.mem_span_singleton.mpr
    (dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ (Nat.le_add_right m t))) (hj (m+t) P H h)))
  rw [hq,map_mul,map_sub,map_natCast,map_natCast,map_natCast,reducedL,Kmass,Nat.cast_mul,
    mul_sub,sub_sub_sub_cancel_left]

theorem holds_root (c : Criterion.{u}) (he : Central E) (hi : IsIdempotentElem E)
    (ih : ∀ P H : Subgroup G, State p P H → P ≠ ⊥ → Holds p (mark P H E)) :
    Holds p (mark ⊥ ⊤ E) := by
  refine eq_of_witt_dvd p k fun m => ?_
  let I := Ideal.span {(p : WittVector p k)^(m+1)}
  apply Ideal.mem_span_singleton.mp
  apply (Ideal.Quotient.eq (I := I)).mp
  rw [map_natCast,map_natCast,Nat.cast_mul]
  exact mass_of_cancel _ he (cancel_lifted c he hi m) ih

end AWC.Block
