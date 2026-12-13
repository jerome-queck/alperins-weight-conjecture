module

public import Block.Correspondence

/-! # Inflation preserves reduction of central characters -/

@[expose] public section
noncomputable section
namespace AWC.Block.Character
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
open AWC.Ordinary
universe u
variable {F k G H : Type u} [Field F] [CharZero F] [Field k] [Group G] [Group H]
    {σ : Integers F →+* k} {Y : SimpleClass k H} {X : SimpleClass F H}

theorem scalar_inflate (f : G →* H) (hf : Surjective f) (a : k[G]) (Y : SimpleClass k H) (v : k) :
    act (inflate f hf Y) a = v • 1 ↔ act Y (push f a) = v • 1 := by
  have he := selected_inflate f hf (a - v • 1 + 1) Y
  rw [map_add,map_sub,map_smul,map_one,Selected,Selected] at he
  rw [map_add,map_sub,map_smul,map_one,add_eq_right,sub_eq_zero] at he
  rw [map_add,map_sub,map_smul,map_one,add_eq_right,sub_eq_zero] at he
  exact he

theorem push_cast (f : G →* H) (a : ℤ[G]) :
    push f (fromInt k a) = fromInt k (mapDomainRingHom ℤ f a) :=
  DFunLike.congr_fun (mapRingHom_comp_mapDomainRingHom (Int.castRingHom k) f).symm a

theorem Matches.inflate (m : Matches σ Y X) (f : G →* H) (hf : Surjective f) :
    Matches σ (AWC.inflate f hf Y) (AWC.inflate f hf X) := by
  intro a ha r e
  have hc : Central (mapDomainRingHom ℤ f a) := by
    have h := push_central f hf (map_central (Int.castRingHom F) ha)
    rw [show mapRingHom G (Int.castRingHom F) a = fromInt F a from rfl,push_cast] at h
    intro z
    apply map_injective (Int.castRingHom F) Int.cast_injective
    rw [map_mul,map_mul]
    exact h _
  rw [scalar_inflate,push_cast] at e ⊢
  exact m _ hc r e

theorem character_inflate (f : G →* H) (hf : Surjective f) (X : SimpleClass k H) :
    character (inflate f hf X) = character X ∘ f := by
  induction X using Quotient.inductionOn with
  | _ S =>
    change character (S.inflate f hf).cls = character S.cls ∘ f
    rw [character_cls,character_cls]
    rfl

end AWC.Block.Character
