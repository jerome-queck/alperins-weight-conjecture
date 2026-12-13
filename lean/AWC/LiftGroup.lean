module

public import AWC.SmallStabilizer
public import AWC.IndexDivisor

/-! # The finite group lifting a cyclic symmetry of a field -/

@[expose] public section
noncomputable section
namespace AWC.Arithmetic
open Function Subgroup AWC.Curve
variable {B U : Type} [Field B] [Field U] [Algebra B U]
    {θ : B ≃+* B} {τ : U ≃+* U} {p b j : ℕ}

def liftGroup (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    Subgroup ((U ≃+* U) × zpowers θ) where
  carrier := {g | Extends g.1 g.2.val}
  one_mem' := fun _ => rfl
  mul_mem' {x y} hx hy := by
    intro a
    change x.1 (y.1 _) = algebraMap B U (x.2.val (y.2.val a))
    rw [hy,hx]
  inv_mem' {x} hx := Extends.symm hx

namespace LiftGroup

def proj (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    liftGroup θ U →* zpowers θ :=
  ⟨⟨fun g => g.val.2,rfl⟩,fun _ _ => rfl⟩

def top (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    liftGroup θ U →* (U ≃+* U) :=
  ⟨⟨fun g => g.val.1,rfl⟩,fun _ _ => rfl⟩

def incl (θ : B ≃+* B) (U : Type) [Field U] [Algebra B U] :
    Gal(U/B) →* liftGroup θ U where
  toFun g := ⟨(g.toRingEquiv,1),g.commutes⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem incl_inj : Injective (incl θ U) := by
  intro x y h
  exact AlgEquiv.ext (fun z => congrArg (fun g => top θ U g z) h)

theorem exact_seq : (incl θ U).range = (proj θ U).ker := by
  ext g
  constructor
  · rintro ⟨x,rfl⟩;rfl
  intro h
  have he : g.val.2 = 1 := h
  have hg : Extends g.val.1 g.val.2.val := g.property
  rw [he] at hg
  let f : Gal(U/B) := {g.val.1 with commutes' := hg}
  exact ⟨f,Subtype.ext (Prod.ext rfl he.symm)⟩

theorem surj (h : Extends τ θ) : Surjective (proj θ U) := by
  rintro ⟨g,hg⟩
  obtain ⟨k,rfl⟩ := mem_zpowers_iff.mp hg
  let x : liftGroup θ U := ⟨(τ,⟨θ,mem_zpowers _⟩),h⟩
  exact ⟨x^k,by rw [map_zpow];exact Subtype.ext (Subgroup.coe_zpow _ _ _)⟩

theorem finite [FiniteDimensional B U] (hf : IsOfFinOrder θ) : Finite (liftGroup θ U) := by
  let _ := hf.finite_zpowers
  exact finite_middle exact_seq

theorem over (g : liftGroup θ U) : Extends (top θ U g) (proj θ U g).val := g.property

theorem power (g : liftGroup θ U) (hf : IsOfFinOrder θ) :
    ∃ j : ℕ, Extends (top θ U g) (θ ^ j) := by
  obtain ⟨j,hj⟩ := hf.mem_powers_iff_mem_zpowers.mpr (proj θ U g).property
  change θ^j = _ at hj
  exact ⟨j,by rw [hj]; exact over g⟩

theorem select [FiniteDimensional B U] (h : Extends τ θ) (hf : IsOfFinOrder θ)
    {H : Subgroup (liftGroup θ U)} (hs : ¬ p^b ∣ H.index) :
    ∃ (j : ℕ) (g : liftGroup θ U), g ∈ H ∧ Extends (top θ U g) (θ ^ j) ∧
      ¬ p^b ∣ j*(H.comap (incl θ U)).index := by
  let _ := hf.finite_zpowers
  let _ := finite (U:=U) hf
  obtain ⟨j,g,hg,he,hd⟩ := small_image exact_seq (surj h) ⟨θ,mem_zpowers _⟩ hs
  refine ⟨j,g,hg,?_,hd⟩
  have ht := over g
  rw [he,Subgroup.coe_pow] at ht
  exact ht

end LiftGroup
end AWC.Arithmetic
