import CyclicAction
import CyclicConj
import CyclicMarks
import CyclicDouble

noncomputable section

namespace AWC.Cyclic.Over

open Function MulAction Subgroup
open scoped BigOperators

universe u
variable {G H A : Type u} [Group G] [Group H] [Group A]

private theorem ker_le_perm (e : Over G H A) {X : Type*} [MulAction H X]
    (triv : ∀ g : G, ∀ x : X, e.inc g • x = x) :
    e.proj.ker ≤ (MulAction.toPermHom H X).ker := by
  intro h hh
  rw [← e.exact] at hh
  obtain ⟨g, rfl⟩ := hh
  exact MonoidHom.mem_ker.mpr (Equiv.ext (triv g))

/-- The quotient action obtained when the embedded kernel acts trivially. -/
@[instance_reducible] def quotientAction (e : Over G H A) (surj : Surjective e.proj)
    {X : Type*} [MulAction H X] (triv : ∀ g : G, ∀ x : X, e.inc g • x = x) :
    MulAction A X :=
  let φ := e.proj.liftOfSurjective surj ⟨MulAction.toPermHom H X, e.ker_le_perm triv⟩
  { smul := fun a x => φ a x
    one_smul := fun x => by change φ 1 x = x; rw [map_one]; rfl
    mul_smul := fun a b x => by change φ (a * b) x = φ a (φ b x); rw [map_mul]; rfl }

theorem quotientAction_proj_smul (e : Over G H A) (surj : Surjective e.proj)
    {X : Type*} [MulAction H X] (triv : ∀ g : G, ∀ x : X, e.inc g • x = x)
    (h : H) (x : X) :
    let _ := e.quotientAction surj triv
    e.proj h • x = h • x := by
  let φ := e.proj.liftOfSurjective surj ⟨MulAction.toPermHom H X, e.ker_le_perm triv⟩
  change φ (e.proj h) x = h • x
  dsimp only [φ, MonoidHom.liftOfSurjective]
  rw [MonoidHom.liftOfRightInverse_comp_apply]
  rfl

theorem quotientAction_stabilizer (e : Over G H A) (surj : Surjective e.proj)
    {X : Type*} [MulAction H X] (triv : ∀ g : G, ∀ x : X, e.inc g • x = x)
    (x : X) :
    let _ := e.quotientAction surj triv
    stabilizer A x = (stabilizer H x).map e.proj := by
  let _ := e.quotientAction surj triv
  change stabilizer A x = (stabilizer H x).map e.proj
  ext a
  obtain ⟨h, rfl⟩ := surj a
  change (e.proj h • x = x) ↔ _
  rw [e.quotientAction_proj_smul surj triv]
  constructor
  · exact fun hx => ⟨h, hx, rfl⟩
  · rintro ⟨j,hj,hp⟩
    change j • x = x at hj
    rw [← e.quotientAction_proj_smul surj triv h, ← hp,
      e.quotientAction_proj_smul surj triv j]
    exact hj

private theorem card_subgroup_stabilizer {X : Type*} [MulAction A X] (x : X) (D : Subgroup A) :
    Nat.card (stabilizer D x) = Nat.card ((stabilizer A x) ⊓ D : Subgroup A) :=
  Nat.card_congr
    { toFun := fun a => ⟨a.val.val, a.property, a.val.property⟩
      invFun := fun a => ⟨⟨a.val, a.property.2⟩, a.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Subgroup second moments for a cyclic quotient determine the ambient action. -/
theorem equivariant_of_total_stabilizer_squares (e : Over G H A) (surj : Surjective e.proj)
    [Finite A] [IsCyclic A] {X Y : Type*} [Finite X] [Finite Y] [MulAction H X] [MulAction H Y]
    (trivX : ∀ g : G, ∀ x : X, e.inc g • x = x)
    (trivY : ∀ g : G, ∀ y : Y, e.inc g • y = y)
    (h : ∀ D : Subgroup A,
      total (fun x : X => Nat.card (((stabilizer H x).map e.proj) ⊓ D : Subgroup A) ^ 2) =
      total (fun y : Y => Nat.card (((stabilizer H y).map e.proj) ⊓ D : Subgroup A) ^ 2)) :
    ∃ f : X ≃ Y, ∀ (b : H) (x : X), f (b • x) = b • f x := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let _ := e.quotientAction surj trivX
  let _ := e.quotientAction surj trivY
  have hm (D : Subgroup A) : (∑ x : X, Nat.card (stabilizer D x)^2) =
      ∑ y : Y, Nat.card (stabilizer D y)^2 := by
    simp_rw [card_subgroup_stabilizer, e.quotientAction_stabilizer surj trivX,
      e.quotientAction_stabilizer surj trivY]
    simpa only [total_eq] using h D
  obtain ⟨f,hf⟩ := CyclicMarks.cyclicMarks_equivariantEquiv hm
  refine ⟨f, fun b x => ?_⟩
  simpa only [e.quotientAction_proj_smul surj trivX, e.quotientAction_proj_smul surj trivY] using
    hf (e.proj b) x

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.equivariant_of_total_stabilizer_squares
