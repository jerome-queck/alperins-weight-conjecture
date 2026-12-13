module

public import AWC.CutInertia
public import AWC.GlueRational

/-! # An ordered system of cuts on the complex sphere -/

@[expose] public section
noncomputable section
namespace AWC.Sphere
open Function Module TauCeti Polynomial Filter Topology
open Set
variable {n : ℕ}

/-- The last step joins the last strip back to the first, at infinity. -/
def advance : Fin (n+1) → Fin (n+1) := Fin.snoc (α:=fun _ => Fin (n+1)) Fin.succ 0

@[simp] theorem advance_cast (i : Fin n) : advance i.castSucc = i.succ := Fin.snoc_castSucc _ _ _
@[simp] theorem advance_last (n : ℕ) : advance (Fin.last n) = 0 := Fin.snoc_last _ _

structure Cuts (n : ℕ) where
  q : Fin (n+1) → Option ℂ
  U : Set ℂ
  D : Set ℂ
  strip : Fin (n+1) → Set ℂ
  distinct : Injective q
  infinity : q (Fin.last n) = none
  openU : IsOpen U
  openD : IsOpen D
  plane : ∀ z, z ∈ U ∪ D ↔ some z ∉ range q
  overlap : ∀ z, z ∈ U ∩ D ↔ ∃ i, z ∈ strip i
  conU : ∀ i, ConnectedBasis (side (q i) U)
  conD : ∀ i, ConnectedBasis (side (q i) D)
  left : ∀ i, (side (q i) (strip i)).NeBot
  right : ∀ i, (side (q i) (strip (advance i))).NeBot
  near : ∀ i, ∀ᶠ z in side (q i) (U ∩ D), z ∈ strip i ∨ z ∈ strip (advance i)

namespace Cuts
variable (s : Cuts n)

theorem cofinite : ∀ᶠ z in Filter.cofinite, z ∈ s.U ∪ s.D := by
  rw [eventually_cofinite]
  simp only [s.plane,not_not]
  exact (finite_range s.q).preimage (show Injective (@some ℂ) from Option.some_injective _).injOn

theorem strip_le (i : Fin (n+1)) : s.strip i ⊆ s.U ∩ s.D :=
  fun _ hz => (s.overlap _).mpr ⟨_,hz⟩

theorem neU (i : Fin (n+1)) : (side (s.q i) s.U).NeBot :=
  (s.left i).mono (side_mono _ ((s.strip_le _).trans inter_subset_left))

theorem neD (i : Fin (n+1)) : (side (s.q i) s.D).NeBot :=
  (s.left i).mono (side_mono _ ((s.strip_le _).trans inter_subset_right))

theorem ne_region : (region s.D).NeBot := (s.neD 0).mono (side_region _ _)

end Cuts

variable {J : Type*} [Group J]

def jump (k : Fin (n+1) → J) (i : Fin (n+1)) := (k i)⁻¹ * k (advance i)

theorem telescope (k : Fin (n+1) → J) :
    (List.ofFn fun i : Fin n => (k i.castSucc)⁻¹ * k i.succ).prod = (k 0)⁻¹ * k (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    simp only [Fin.castSucc_zero,Fin.castSucc_succ]
    rw [ih (fun i => k i.succ)]
    simp [← mul_assoc]

theorem jump_prod (k : Fin (n+1) → J) : (List.ofFn (jump k)).prod = 1 := by
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append,List.prod_singleton]
  simp only [jump,advance_cast,advance_last,telescope]
  group

end AWC.Sphere
