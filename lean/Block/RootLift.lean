module

public import Block.Subgroups

/-! # A common cyclic test for both sheets -/

@[expose] public section
noncomputable section
namespace AWC.Block.Marked
open Function Module IntermediateField TauCeti Subgroup AWC.Arithmetic AWC.Curve
open scoped Classical
universe u
open AWC.Sheets
variable {K C : Type} [Field K] [Field C] [Algebra K C] [IsAlgClosed C] {z : K} {m : ℕ}

theorem lift_root (hm : m ≠ 0) (hz : orderOf z = m) :
    ∃ ζ : rootsOfUnity (2*m) C, algebraMap K C z = (ζ.val : C)^2 := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K C z) (by decide : 0 < 2)
  have h : x^(2*m) = 1 := by
    rw [pow_mul,hx,← map_pow,← hz,pow_orderOf_eq_one,map_one]
  have hn : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (mul_ne_zero (by decide) hm)] at h
    exact zero_ne_one h
  let y := Units.mk0 x hn
  exact ⟨⟨y,(mem_rootsOfUnity _ _).mpr (Units.ext h)⟩,hx.symm⟩

theorem two_labels {r : ℕ} {d : Fin r → Profile} (h : ∑ i, (d i).turns = 4) :
    ∃ i j : Fin r, i ≠ j := by
  have hh := Finset.sum_le_card_nsmul Finset.univ (fun i => (d i).turns) 1
    (fun i _ => by unfold Profile.turns flag;split <;> simp)
  rw [h,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hh
  exact ⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩

theorem separate {J W Z : Type*} [Group J] [Group W] [Group Z]
    {r : ℕ} {g : Fin r → J} (hg : Loops g) (hr : Realizes g (W × Z)) :
    Realizes g W ∧ Realizes g Z :=
  ⟨hr.smaller hg (MonoidHom.inl W Z) (fun _ _ he => congrArg Prod.fst he),
   hr.smaller hg (MonoidHom.inr W Z) (fun _ _ he => congrArg Prod.snd he)⟩

end AWC.Block.Marked
