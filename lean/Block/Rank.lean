-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Diagonal
public import TauCeti.GroupTheory.Subgroup.Centralizer

/-! # Ranks and Brauer’s section formula -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

/-! ## Brauer’s section formula over the residue field -/

section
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

end

/-! ## Transporting central elements and selected simples -/

section
variable {p : ℕ} {k G H : Type u} [Field k] [Group G] [Group H] [Finite G]

theorem simpleCount_coeff (p : ℕ) [Fact p.Prime] [CharP k p] (e : G ≃* H) (a : k[G]) (b : k[H])
    (h : ∀ x, a.coeff x = b.coeff (e x)) : simpleCount a = simpleCount b := by
  have hk : IsPGroup p e.toMonoidHom.ker := by
    rw [MonoidHom.ker_eq_bot _ e.injective]
    exact IsPGroup.of_bot
  rw [simpleCount_push e.toMonoidHom e.surjective hk,push_coeff e a b h]

def centEquiv {x y : G} (g : G) (h : g*x*g⁻¹ = y) : Z x ≃* Z y :=
  (MulAut.conj g).centralizerMap (by rw [Set.image_singleton]; exact congrArg singleton h)

theorem simpleCount_conjugate (p : ℕ) [Fact p.Prime] [CharP k p] {E : k[G]} (he : Central E)
    {x y : G} (h : ConjClasses.mk x = ConjClasses.mk y) :
    simpleCount (cut (Z x) E) = simpleCount (cut (Z y) E) := by
  obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  apply simpleCount_coeff p (centEquiv g hg)
  intro t
  rw [cut_coeff,cut_coeff,centEquiv,MulEquiv.centralizerMap_apply_coe]
  exact (conj_coeff he g t.val).symm

theorem simpleCount_top (p : ℕ) [Fact p.Prime] [CharP k p] (E : k[G]) :
    simpleCount (cut ⊤ E) = simpleCount E := by
  exact simpleCount_coeff p Subgroup.topEquiv _ _ fun x => cut_coeff _ _ _

theorem sum_restrict {ι R : Type*} [Fintype ι] [AddCommMonoid R] (P : ι → Prop) [DecidablePred P]
    [Fintype {x // P x}] (f : ι → R) :
    ∑ x : {x // P x}, f x.val = ∑ x : ι, if P x then f x else 0 := by
  apply Fintype.sum_of_injective _ (Subtype.val_injective (p:=P))
  · exact fun x h => ite_eq_right fun hx => h ⟨⟨x,hx⟩,rfl⟩
  · exact fun x => (ite_eq_left x.property).symm

end

/-! ## Section formula summed over elements -/

variable {p : ℕ} {k G : Type u} [Field k] [Group G] [Finite G] {E : k[G]}

def singular (p : ℕ) (E : k[G]) (x : G) : ℕ :=
  if PElem p x ∧ x ≠ 1 then Nat.card (Z x) * simpleCount (cut (Z x) E) else 0

omit [Finite G] in
theorem Z_one : Z (1 : G) = ⊤ := by
  ext x
  rw [Z,mem_centralizer_singleton_iff]
  exact iff_of_true (Commute.one_right _) (mem_top _)

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem section_mass (p : ℕ) [Fact p.Prime] [CharP k p] [Fintype G]
    (he : Central E) (hi : IsIdempotentElem E) :
    Nat.card G * K E = Nat.card G * simpleCount E + ∑ x : G, singular p E x := by
  let _ := Fintype.ofFinite (ConjClasses G)
  let _ := Fintype.ofFinite (PClass p G)
  let f (c : ConjClasses G) := simpleCount (cut (Z (rep c)) E)
  let v (c : ConjClasses G) := if PElem p (rep c) then f c else 0
  have hk : K E = ∑ c, v c := by
    rw [sections (p:=p) he hi]
    exact sum_restrict (fun c : ConjClasses G => PElem p (rep c)) f
  have h : Nat.card G * K E = ∑ x : G, Nat.card (Z x) * v (ConjClasses.mk x) := by
    rw [hk]
    apply Nat.cast_injective (R:=ℤ)
    simp only [Nat.cast_mul,Nat.cast_sum]
    exact weighted_classes (fun c => (v c : ℤ))
  have ht (x : G) : Nat.card (Z x) * v (ConjClasses.mk x) =
      (if x = 1 then Nat.card G * simpleCount E else 0) + singular p E x := by
    unfold v f singular
    rw [pelem_congr (mk_rep _),simpleCount_conjugate p he (mk_rep _)]
    by_cases hx : x = 1
    · subst x
      rw [ite_eq_left pelem_one,ite_eq_left rfl,ite_eq_right (by simp),Z_one,card_top,
        simpleCount_top p,add_zero]
    rw [ite_eq_right hx,zero_add]
    by_cases hu : PElem p x
    · rw [ite_eq_left hu,ite_eq_left ⟨hu,hx⟩]
    · rw [ite_eq_right hu,ite_eq_right (fun h => hu h.1),mul_zero]
  rw [h]
  simp only [ht,Finset.sum_add_distrib]
  simp

end AWC.Block
