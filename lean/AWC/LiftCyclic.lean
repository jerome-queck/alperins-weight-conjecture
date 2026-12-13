module

public import AWC.MixedField
public import AWC.OrbitFamily

/-! # Lifting a cyclic motion without increasing its period -/

@[expose] public section
noncomputable section
namespace AWC.Valued
open Module Function Cardinal
variable {A K L Γ κ S T : Type} [Field A] [Field K] [Field L] [Field κ] [Field S] [Field T]
    [LinearOrderedCommGroupWithZero Γ] {a : Valuation A Γ} {v : Valuation K Γ} {w : Valuation L Γ}


theorem lift_cyclic [IsAlgClosed A] [Countable A] [Countable Γ] [Countable κ]
    [CharZero A] {p : ℕ} [Fact p.Prime] (r : Reduction a κ) (ho : Surjective a) (hp : a p < 1)
    [Algebra κ T] [Countable T] (δ : Gal(T/κ)) {n : ℕ} (hn : 0 < n) (hd : δ^n = 1) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra A L) (w : Valuation L Γ) (s : Reduction w T)
      (β : Gal(L/A)), Prolongation r s ∧ Complete w ∧ β^n = 1 ∧
        Lifts s β.toRingEquiv δ.toRingEquiv := by
  let H := Subgroup.zpowers δ
  have hfin : IsOfFinOrder δ := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hd⟩
  let _ : Finite H := hfin.finite_zpowers
  let F := IntermediateField.fixedField H
  have _ : FiniteDimensional F T := show FiniteDimensional (FixedPoints.subfield H T) T from
    inferInstance
  have _ : IsGalois F T := IsGalois.of_fixed_field T H
  let d : Gal(T/F) := { δ.toRingEquiv with
    commutes' := fun x => x.property (⟨δ,Subgroup.mem_zpowers δ⟩ : H) }
  have he : d^n = 1 := by
    let f := AlgEquiv.restrictScalarsHom (A := T) (S := F) κ
    have hi : Injective f := fun _ _ e => AlgEquiv.ext fun y => DFunLike.congr_fun e y
    apply hi
    rw [map_pow,map_one]
    exact hd
  obtain ⟨K,_,_,v,q,P,hk⟩ := mixed_field r ho hp F
  let _ := hk.char
  obtain ⟨L,_,_,_,_,w,s,Q,hb⟩ := galois_lift q hk.spherical hk.onto hk.root T
  let _ := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let _ : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨b,hb'⟩ := hb.surjective d
  let β := AlgEquiv.restrictScalarsHom A b
  have hb1 : b^n = 1 := by
    apply hb.injective
    rw [map_pow,map_one,hb',he]
  refine ⟨L,inferInstance,inferInstance,w,s,β,P.trans Q,hk.finite Q.over,?_,
    Q.preserves hk.spherical hk.onto b,fun x hx => ?_⟩
  · rw [show β = AlgEquiv.restrictScalarsHom A b from rfl,← map_pow,hb1,map_one]
  · change d (s.red x) = s.red (b x)
    rw [← hb']
    exact Q.act_red (Q.preserves hk.spherical hk.onto b) hx

end AWC.Valued
