module

public import Block.Assignment
public import Block.BlockScalar

/-! # Brauer induction on the whole centre -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {p : ℕ} [Fact p.Prime] {F k G : Type u} [Field F] [IsAlgClosed F] [CharZero F]
    [Field k] [IsAlgClosed k] [CharP k p] [Group G] [Finite G]
variable {E : k[G]}

/-- The central character of the inflated ordinary character, evaluated on the
coefficient restriction of a central element. -/
def inducedValue (σ : Integers F →+* k) (W : Ordinary.Pair p F G) (a : k[G]) : k :=
  residue σ (inflate (π W.1.val) (QuotientGroup.mk'_surjective _) (ordinaryClass W.2))
    (cut (N W.1.val) a)

/-- The central-character definition of block induction, tested on the whole centre. -/
def Induces (σ : Integers F →+* k) (E : k[G]) (W : Ordinary.Pair p F G) : Prop :=
  ∀ a : k[G], Central a → ∀ X : SimpleClass k G, Selected E X →
    act X a = inducedValue σ W a • 1

theorem assigned_iff_induces (σ : Integers F →+* k) (h : IsBlock E) (W : Ordinary.Pair p F G) :
    Assigned σ E W ↔ Induces σ E W := by
  constructor
  · intro hw a ha X hx
    obtain ⟨Y,hy⟩ := (correspondence (G := Local W.1.val) p σ).surjective W.2
    have m := (matches_iff σ Y _).mpr hy
    have sy : Selected (atSubgroup W.1.val E) Y.val :=
      (assignment_iff (Q := W.1) (Y := Y) h.central m).mp hw
    obtain ⟨r,hr⟩ := central_scalar X ha
    have hy' := h.local_scalar hx W.1.property sy ha hr
    let f := π W.1.val
    have hf : Surjective f := QuotientGroup.mk'_surjective _
    have hv : act Y.val (atSubgroup W.1.val a) = inducedValue σ W a • 1 :=
      (scalar_inflate f hf (cut _ a) Y.val _).mp
        ((m.inflate f hf).action (cut_central _ ha))
    have eq : r = inducedValue σ W a :=
      smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y.val)) ≠ 0) (hy'.symm.trans hv)
    rw [hr,eq]
  · intro hw
    obtain ⟨X,hx⟩ := h.simple
    have he := hw E h.central X hx
    change inducedValue σ W E = 1
    exact smul_left_injective k (one_ne_zero : (1 : Module.End k (M X)) ≠ 0)
      (he.symm.trans ((show act X E = 1 from hx).trans (one_smul k _).symm))

theorem weight_induction (σ : Integers F →+* k) (h : IsBlock E) (W : Ordinary.Pair p F G) :
    assigned σ h.central (Quotient.mk _ W) ↔ Induces σ E W :=
  assigned_iff_induces σ h W

end AWC.Block.Character
