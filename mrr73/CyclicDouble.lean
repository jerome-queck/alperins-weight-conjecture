import CyclicBridge
import CyclicConj
import CyclicAction
import Block.Projection

noncomputable section
open MulAction Function Subgroup
open scoped MonoidAlgebra Classical
namespace AWC.Cyclic
universe u v

def total {X : Type*} [Finite X] (f : X → ℕ) := let _ := Fintype.ofFinite X; ∑ x, f x

theorem total_eq {X : Type*} [Fintype X] (f : X → ℕ) : total f = ∑ x, f x := by
  unfold total
  rw [Subsingleton.elim (Fintype.ofFinite X) (inferInstance : Fintype X)]

theorem total_congr {X Y : Type*} [Finite X] [Finite Y] (e : X ≃ Y)
    (f : X → ℕ) (g : Y → ℕ) (h : ∀ x, f x = g (e x)) : total f = total g := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  exact Fintype.sum_equiv e f g h

theorem orbit_card {H X : Type*} [Group H] [MulAction H X] (x : X) :
    Nat.card (orbit H x) * Nat.card (stabilizer H x) = Nat.card H := by
  rw [Nat.card_congr (orbitEquivQuotientStabilizer H x)]
  exact (Subgroup.card_eq_card_quotient_mul_card_subgroup _).symm

namespace Over
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]
variable (e : Over G H A)

def inertiaSize {X : Type*} [MulAction H X] (x : X) :=
  Nat.card ((stabilizer H x).map e.proj)

theorem card_stab {X : Type*} [MulAction H X] (x : X)
    (h : ∀ g, e.inc g • x = x) :
    Nat.card (stabilizer H x) = Nat.card G * e.inertiaSize x := by
  let S := stabilizer H x
  let i : G →* S := e.inc.codRestrict S fun g => h g
  let r := e.proj.comp S.subtype
  have hi : Injective i := fun _ _ he => e.inj (congrArg Subtype.val he)
  have hk : r.rangeRestrict.ker = i.range := by
    ext y
    constructor
    · intro hy
      have hy' : y.val ∈ e.inc.range := by
        rw [e.exact]
        exact congrArg Subtype.val (show r.rangeRestrict y = 1 from hy)
      obtain ⟨g,hg⟩ := hy'
      exact ⟨g,Subtype.ext hg⟩
    · rintro ⟨g,rfl⟩
      exact Subtype.ext (e.zero g)
  have hr : r.range = S.map e.proj := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  change Nat.card S = Nat.card G * Nat.card (S.map e.proj)
  rw [card_source r.rangeRestrict r.rangeRestrict_surjective,hk,hr,
    Nat.card_congr (MonoidHom.ofInjective hi).symm.toEquiv]

theorem double_count {X Y : Type*} [Finite X] [Finite Y] [Finite H] [Finite G]
    [MulAction H X] (triv : ∀ (x : X) (g : G), e.inc g • x = x)
    (R : X → Y → Prop) (P : X → Prop) (T : Y → Prop)
    (pres : ∀ x y, R x y → (P x ↔ T y))
    (fib : ∀ x, Nat.card {y // R x y} = e.inertiaSize x)
    (single : ∀ y, ∃ x, ∀ z, R z y ↔ z ∈ orbit H x) :
    Nat.card H * Nat.card {y // T y} =
      Nat.card G * total (fun x : {x // P x} => e.inertiaSize x.val ^ 2) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let w (x : X) (y : Y) := if R x y ∧ P x then Nat.card (stabilizer H x) else 0
  have row (x : X) : ∑ y, w x y = if P x then Nat.card G * e.inertiaSize x ^ 2 else 0 := by
    by_cases h : P x
    · simp only [w,h,and_true,ite_true]
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card,fib,e.card_stab x (triv x),sq]
      ac_rfl
    · simp [w,h]
  have col (y : Y) : ∑ x, w x y = if T y then Nat.card H else 0 := by
    obtain ⟨x,hx⟩ := single y
    have aux (z : X) : w z y =
        if z ∈ orbit H x ∧ T y then Nat.card (stabilizer H x) else 0 := by
      by_cases h : R z y
      · have eq := orbit_eq_iff.mpr ((hx z).mp h)
        have hs := orbit_card (H := H) z
        rw [eq,← orbit_card (H := H) x] at hs
        have : Nonempty (orbit H x) := ⟨⟨x,mem_orbit_self x⟩⟩
        have hn := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := orbit H x)) hs
        simp only [w,h,(hx z).mp h,pres z y h,hn]
      · simp [w,← hx z,h]
    simp_rw [aux]
    by_cases ht : T y
    · simp only [ht,and_true,ite_true]
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,← Fintype.card_subtype,
        ← Nat.card_eq_fintype_card]
      exact orbit_card x
    · simp [ht]
  calc
    _ = ∑ y, ∑ x, w x y := by
      simp_rw [col]
      rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,(Nat.card_eq_fintype_card (α := {y // T y})),
        Fintype.card_subtype,mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [row]
      rw [← Finset.sum_filter, total_eq, ← Finset.mul_sum]
      exact congrArg (Nat.card G * ·) (Finset.sum_subtype _ (by simp) (fun x => e.inertiaSize x ^ 2))

end Over
end AWC.Cyclic
