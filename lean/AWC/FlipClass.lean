module

public import AWC.LocalLabels

/-! # The three class sums for a two-sheet count -/

@[expose] public section
noncomputable section
namespace AWC.Sheets
open Function
variable {G J : Type*} [Group G] [Group J] {p n r : ℕ}
open Side Double
open scoped Classical MonoidAlgebra
open MonoidAlgebra

variable [Fintype G]

def push (p : ℕ) (f : G →* Double G) : ℤ[Double G] :=
  ∑ a : Branch p G, of ℤ (Double G) (f a.val)

def flips (G : Type*) [Group G] [Fintype G] : ℤ[Double G] :=
  ∑ a : G, of ℤ (Double G) (Double.flip a)

abbrev c₀ (p : ℕ) (G : Type*) [Group G] [Fintype G] := push p (first (G:=G))
abbrev c₁ (p : ℕ) (G : Type*) [Group G] [Fintype G] := push p (second (G:=G))

theorem push_flag (p : ℕ) (f : G →* Double G) (a : Prop) :
    push p f ^ flag a = ∑ x : Allowed p a G, of ℤ (Double G) (f x.val) := by
  by_cases ha : a
  · rw [flag,ite_eq_left ha,pow_one,push]
    exact Fintype.sum_equiv (Equiv.subtypeEquiv (Equiv.refl G)
      (by intro x;simp [good,ha])) _ _ fun _ => rfl
  let _ : Unique (Allowed p a G) :=
    { default := ⟨1,by simp [good,ha]⟩
      uniq := fun x => Subtype.ext (show x.val = 1 from by simpa [good,ha] using x.property) }
  rw [Fintype.sum_unique,flag,ite_eq_right ha,pow_zero]
  exact ((congrArg (of ℤ (Double G)) (map_one f)).trans (map_one _)).symm

theorem commute_sheets : Commute (c₀ p G) (c₁ p G) := by
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  change _ * _ = _ * _
  rw [← map_mul,← map_mul,first_second,second_first]

theorem commute_first (x : G) : Commute (of ℤ (Double G) (first x)) (flips G) := by
  rw [flips,Commute,SemiconjBy,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft x)
  intro a
  rw [← map_mul,← map_mul]
  apply congrArg
  change first x * Double.flip a = Double.flip (x*a) * first x
  apply same
  · exact (mul_one _).symm
  · change 1*a⁻¹ = (x*a)⁻¹*x
    simp [mul_assoc]
  · rfl

theorem commute_second (x : G) : Commute (of ℤ (Double G) (second x)) (flips G) := by
  rw [flips,Commute,SemiconjBy,Finset.sum_mul,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulRight x⁻¹)
  intro a
  rw [← map_mul,← map_mul]
  apply congrArg
  change second x * Double.flip a = Double.flip (a*x⁻¹) * second x
  apply same
  · change 1*a = a*x⁻¹*x
    simp
  · change x*a⁻¹ = (a*x⁻¹)⁻¹*1
    simp
  · rfl

theorem commute_left : Commute (c₀ p G) (flips G) :=
  Commute.sum_left _ _ _ fun _ _ => commute_first _

theorem commute_right : Commute (c₁ p G) (flips G) :=
  Commute.sum_left _ _ _ fun _ _ => commute_second _

theorem switch_step : c₁ p G * flips G = c₀ p G * flips G := by
  rw [commute_left.eq,c₁,c₀,push,push,flips,Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  let e := (MulAut.conj a).toEquiv.subtypeEquiv
    (p:=fun x => PElem p x ∧ x ≠ 1) (q:=fun x => PElem p x ∧ x ≠ 1) (fun x => by
      have h := (good_conj (p:=p) (m:=True) a x).symm
      simp only [good,ite_true] at h
      exact h)
  apply Fintype.sum_equiv e
  intro b
  rw [← map_mul,← map_mul]
  apply congrArg
  change second b.val * Double.flip a = Double.flip a * first (a*b.val*a⁻¹)
  apply same
  · change 1*a = a*1
    simp
  · change b.val*a⁻¹ = a⁻¹*(a*b.val*a⁻¹)
    simp [mul_assoc]
  · rfl

end AWC.Sheets
