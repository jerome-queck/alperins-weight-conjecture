module

public import Block.Diagonal

/-! # Brauer’s section formula over the residue field -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u
open Module LinearMap
variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G] {E : k[G]}

section
variable {V I : Type*} [AddCommGroup V] [Module k V]

def compress (P : I → Prop) (D : Module.End k V) (T : V →ₗ[k] (I → k)) :
    LinearMap.range D →ₗ[k] ({i : I // P i} → k) :=
  (LinearMap.funLeft k k Subtype.val).comp (T.comp (LinearMap.range D).subtype)

theorem compress_surjective (P : I → Prop) (D : Module.End k V) (T : V →ₗ[k] (I → k))
    (ht : Surjective T)
    (h : ∀ x i, T (D x) i = if P i then T x i else 0) :
    Surjective (compress P D T) := by
  intro f
  obtain ⟨v,hv⟩ := ht (Function.extend (fun i : {i // P i} => i.val) f 0)
  refine ⟨⟨D v,v,rfl⟩,?_⟩
  ext i
  change T (D v) i.val = _
  rw [h,ite_eq_left i.property,hv]
  exact Subtype.val_injective.extend_apply _ _ _

theorem compress_kernel (P : I → Prop) (D : Module.End k V) (T : V →ₗ[k] (I → k))
    (h : ∀ x i, T (D x) i = if P i then T x i else 0)
    {x : LinearMap.range D} (hx : compress P D T x = 0) : T x.val = 0 := by
  ext i
  by_cases hi : P i
  · exact congrFun hx ⟨i,hi⟩
  obtain ⟨v,hv⟩ := x.property
  rw [← hv,h,ite_eq_right hi]
  rfl

variable [Finite I]

theorem rank_diagonal (P : I → Prop) (D : Module.End k V) (T : V ≃ₗ[k] (I → k))
    (h : ∀ x i, T (D x) i = if P i then T x i else 0) :
    finrank k (LinearMap.range D) = Nat.card {i // P i} := by
  let _ := Fintype.ofFinite {i // P i}
  have hb : Bijective (compress P D T.toLinearMap) := by
    refine ⟨?_,compress_surjective P D T.toLinearMap T.surjective h⟩
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    apply T.injective
    exact (compress_kernel P D T.toLinearMap h hx).trans (map_zero T).symm
  rw [(LinearEquiv.ofBijective _ hb).finrank_eq,Module.finrank_pi,Nat.card_eq_fintype_card]

theorem rank_remainder [Module.Finite k V]
    (P : I → Prop) (D B : Module.End k V) (T : V →ₗ[k] (I → k)) (ht : Surjective T)
    (h : ∀ x i, T (D x) i = if P i then T x i else 0)
    (hb : ∀ x, D (B x) = B x) (hz : ∀ x, T (B x) = 0)
    (hf : ∀ x : LinearMap.range D, T x.val = 0 → B x.val = x.val) :
    finrank k (LinearMap.range B) + Nat.card {i // P i} = finrank k (LinearMap.range D) := by
  let _ := Fintype.ofFinite {i // P i}
  let q := compress P D T
  have hq : Surjective q := compress_surjective P D T ht h
  let i := (LinearMap.range D).subtype.comp (LinearMap.ker q).subtype
  let e : LinearMap.ker q →ₗ[k] LinearMap.range B := i.codRestrict _ (fun x =>
    ⟨x.val.val,hf x.val (compress_kernel P D T h x.property)⟩)
  have he : Bijective e := by
    constructor
    · intro x y hxy
      have hx := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext hx)
    · rintro ⟨x,v,rfl⟩
      let y : LinearMap.range D := ⟨B v,B v,hb v⟩
      have hy : q y = 0 := funext fun j => congrFun (hz v) j.val
      exact ⟨⟨y,hy⟩,rfl⟩
  have hink := LinearMap.finrank_range_add_finrank_ker q
  rw [LinearMap.range_eq_top.mpr hq,finrank_top,Module.finrank_pi,
    (LinearEquiv.ofBijective _ he).finrank_eq,Nat.add_comm] at hink
  rw [Nat.card_eq_fintype_card]
  exact hink
end

def K (E : k[G]) : ℕ := finrank k (LinearMap.range (classOp E))

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem sections (he : Central E) (hi : IsIdempotentElem E) [Fintype (PClass p G)] :
    K E = ∑ c : PClass p G, simpleCount (cut (Z c.u) E) := by
  let e : {i : CharacterIndex p k G // hits E i} ≃
      Σ c : PClass p G, {X : SimpleClass k (Z c.u) // Selected (cut (Z c.u) E) X} :=
    ⟨fun x => ⟨x.val.1,⟨x.val.2,x.property⟩⟩, fun x => ⟨⟨x.1,x.2.val⟩,x.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [K,rank_diagonal (hits E) _ (diagonal p) (diagonal_action he hi),Nat.card_congr e,
    Nat.card_sigma]
  rfl

end AWC.Block
