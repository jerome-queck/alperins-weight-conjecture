module

public import Block.Separation
public import Block.Selection

/-! # The reduced ordinary central character -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {F k G : Type u} [Field F] [Field k] [Group G] [Finite G]

/-- The integral class sum at c. -/
def classSum (c : ConjClasses G) : ℤ[G] :=
  fromCoeffs fun g => if ConjClasses.mk g = c then 1 else 0

theorem classSum_central (c : ConjClasses G) : Central (classSum c) :=
  central_of_coeff fun x y h => by simp only [classSum,coeff_fromCoeffs,h]

theorem central_expansion [Fintype (ConjClasses G)] {E : k[G]} (h : Central E) :
    (∑ c : ConjClasses G, E.coeff (rep c) • fromInt k (classSum c)) = E := by
  ext g
  rw [coeff_sum,Finsupp.finsetSum_apply,Finset.sum_eq_single (ConjClasses.mk g)]
  · simp only [coeff_smul,Finsupp.smul_apply,fromInt,coeff_mapRingHom,classSum,coeff_fromCoeffs,
      ite_true,map_one,smul_eq_mul,mul_one]
    exact h.coeff (mk_rep _)
  · intro c _ hn
    simp [fromInt,classSum,Ne.symm hn]
  · simp

variable [IsAlgClosed F]

/-- The ordinary central character, evaluated on an integral class sum. -/
def value (X : SimpleClass F G) (c : ConjClasses G) : Integers F :=
  (scalar_exists X (classSum_central c)).choose

theorem value_spec (X : SimpleClass F G) (c : ConjClasses G) :
    act X (fromInt F (classSum c)) = (value X c : F) • 1 :=
  (scalar_exists X (classSum_central c)).choose_spec

/-- Reduce the ordinary central character on class sums and extend linearly. -/
def residue (σ : Integers F →+* k) (X : SimpleClass F G) (E : k[G]) : k :=
  let _ := Fintype.ofFinite (ConjClasses G)
  ∑ c : ConjClasses G, E.coeff (rep c) * σ (value X c)

variable {σ : Integers F →+* k} {X : SimpleClass F G} {Y : SimpleClass k G} {E : k[G]}

theorem Matches.action (m : Matches σ Y X) (h : Central E) :
    act Y E = residue σ X E • 1 := by
  let _ := Fintype.ofFinite (ConjClasses G)
  conv => lhs; rw [← central_expansion h,map_sum]
  rw [residue,Finset.sum_smul]
  exact Finset.sum_congr rfl fun c _ => by
    rw [map_smul,m _ (classSum_central c) _ (value_spec X c),mul_smul]

theorem Matches.selected (m : Matches σ Y X) (h : Central E) :
    Selected E Y ↔ residue σ X E = 1 := by
  rw [Selected,m.action h]
  exact ⟨fun he => smul_left_injective k (one_ne_zero : (1 : Module.End k (M Y)) ≠ 0)
    (he.trans (one_smul _ _).symm),fun he => by rw [he,one_smul]⟩

end AWC.Block.Character
