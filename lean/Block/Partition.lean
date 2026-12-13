module

public import Block.BrauerInduction
public import Block.UniqueBlock

/-! # The block partitions of the global and local sets -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] [CharP k p]

theorem simple_unique_block (X : SimpleClass k G) : ∃! E : k[G], IsBlock E ∧ Selected E X :=
  unique_block (act X).toAddMonoidHom (map_one (act X))
    (fun _ _ _ _ => map_mul (act X) _ _) (fun _ he hi => selected_or_zero he hi X)

omit [IsAlgClosed k] in
theorem atSubgroup_one (Q : Subgroup G) : atSubgroup Q (1 : k[G]) = 1 := by
  have h : (⟨1,(N Q).one_mem⟩ : N Q) = 1 := rfl
  rw [← map_one (of k G),atSubgroup_mem Q (N Q).one_mem,h,map_one,map_one]

theorem weight_unique_block (W : Weight.Pair p k G) :
    ∃! E : k[G], IsBlock E ∧ belongs E W := by
  let Q := W.1.val
  let Y := W.2.val
  let L := (act Y).toAddMonoidHom.comp (atSubgroup Q).toAddMonoidHom
  apply unique_block L
  · change act Y (atSubgroup Q 1) = 1
    rw [atSubgroup_one,map_one]
  · intro a b ha hb
    change act Y (atSubgroup Q (a*b)) = act Y (atSubgroup Q a) * act Y (atSubgroup Q b)
    rw [atSubgroup_mul W.1.property ha hb,map_mul]
  · intro a ha hi
    exact selected_or_zero (atSubgroup_central W.1.property ha)
      (atSubgroup_idem W.1.property ha hi) Y

namespace Character
variable {F : Type u} [Field F] [IsAlgClosed F] [CharZero F]

theorem ordinary_unique_block (σ : Integers F →+* k) (W : Ordinary.Pair p F G) :
    ∃! E : k[G], IsBlock E ∧ Induces σ E W := by
  obtain ⟨Y,hY⟩ := (correspondence (G := Local W.1.val) p σ).surjective W.2
  have m := (matches_iff σ Y _).mpr hY
  have h (E : k[G]) (he : IsBlock E) :
      Induces σ E W ↔ belongs E (p := p) ⟨W.1,Y⟩ :=
    (assigned_iff_induces σ he W).symm.trans (assignment_iff (Q := W.1) (Y := Y) he.central m)
  obtain ⟨E,⟨he,hw⟩,hu⟩ := weight_unique_block (p := p) (k := k) (G := G) ⟨W.1,Y⟩
  exact ⟨E,⟨he,(h E he).mpr hw⟩,fun a ha => hu a ⟨ha.1,(h a ha.1).mp ha.2⟩⟩

end Character

end AWC.Block
