module

public import Block.Transport
public import Block.ClassRing

/-! # Section formula summed over elements -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G] {E : k[G]}

def singular (p : ℕ) (E : k[G]) (x : G) : ℕ :=
  if PElem p x ∧ x ≠ 1 then Nat.card (Z x) * simpleCount (cut (Z x) E) else 0

omit [Finite G] in
theorem Z_one : Z (1 : G) = ⊤ := by
  ext x
  rw [Z,mem_centralizer_singleton_iff]
  exact iff_of_true (Commute.one_right _) (mem_top _)

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem section_mass (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype G]
    (he : Central E) (hi : IsIdempotentElem E) :
    Nat.card G * K E = Nat.card G * simpleCount E + ∑ x : G, singular p E x := by
  let _ := Fintype.ofFinite (ConjClasses G)
  let _ := Fintype.ofFinite (PClass p G)
  let f (c : ConjClasses G) := simpleCount (cut (Z (rep c)) E)
  let v (c : ConjClasses G) := if PElem p (rep c) then f c else 0
  have hk : K E = ∑ c, v c := by
    rw [sections (p:=p) he hi]
    exact sum_restrict (fun c : ConjClasses G => PElem p (rep c)) f
  have h : Nat.card G * K E = ∑ x : G, Nat.card (Z x) * v (ConjClasses.mk x) := by
    rw [hk]
    apply Nat.cast_injective (R:=ℤ)
    simp only [Nat.cast_mul,Nat.cast_sum]
    exact weighted_classes (fun c => (v c : ℤ))
  have ht (x : G) : Nat.card (Z x) * v (ConjClasses.mk x) =
      (if x = 1 then Nat.card G * simpleCount E else 0) + singular p E x := by
    unfold v f singular
    rw [pelem_congr (mk_rep _),simpleCount_conjugate p he (mk_rep _)]
    by_cases hx : x = 1
    · subst x
      rw [ite_eq_left pelem_one,ite_eq_left rfl,ite_eq_right (by simp),Z_one,card_top,
        simpleCount_top p,add_zero]
    rw [ite_eq_right hx,zero_add]
    by_cases hu : PElem p x
    · rw [ite_eq_left hu,ite_eq_left ⟨hu,hx⟩]
    · rw [ite_eq_right hu,ite_eq_right (fun h => hu h.1),mul_zero]
  rw [h]
  simp only [ht,Finset.sum_add_distrib]
  simp

end AWC.Block
