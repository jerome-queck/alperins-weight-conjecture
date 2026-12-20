-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import AWC.ExcludeSymmetry
public import AWC.ExtendValuation
public import AWC.GaloisLift

/-! # Constructing the compatible simultaneous reductions from a single extension -/

@[expose] public section
noncomputable section
namespace AWC.Valued

section
open Function
variable {B Y E L Γ : Type*} [Field B] [Field Y] [Field E] [Field L]
    [LinearOrderedCommGroupWithZero Γ] {u : Valuation B Γ} {w : Valuation Y Γ}
    {r : Reduction u E} {s : Reduction w L}

variable [Algebra B Y] [Algebra E L]

def Reduction.along (s : Reduction w L) (g : Gal(Y/B)) :
    Reduction (w.comap g.toRingEquiv.toRingHom) L where
  red x := s.red (g x)
  add {x y} hx hy := by rw [map_add]; exact s.add hx hy
  mul {x y} hx hy := by rw [map_mul]; exact s.mul hx hy
  zero hx := s.zero hx
  one := by rw [map_one,s.one]
  onto a := by
    obtain ⟨x,hx,rfl⟩ := s.onto a
    refine ⟨g.symm x,?_,?_⟩
    · change w (g (g.symm x)) ≤ 1
      rwa [g.apply_symm_apply]
    · rw [g.apply_symm_apply]

def orbitVal (B : Type*) [Field B] [Algebra B Y] (w : Valuation Y Γ) (g : Gal(Y/B)) :=
  w.comap g.toRingEquiv.toRingHom

abbrev ValOrbit (B : Type*) [Field B] [Algebra B Y] (w : Valuation Y Γ) :=
  Set.range (orbitVal B w)

variable {K S : Type*} [Field K] [Field S] [Algebra K B] [Algebra K Y] [IsScalarTower K B Y]
    [Algebra S E] [Algebra S L] [IsScalarTower S E L] {v : Valuation K Γ} {q : Reduction v S}

theorem Prolongation.trans (a : Prolongation q r) (b : Prolongation r s) :
    Prolongation q s where
  over c := by rw [IsScalarTower.algebraMap_apply K B Y,b.over,a.over]
  restrict c hc := by
    rw [IsScalarTower.algebraMap_apply K B Y,b.restrict _ (by rwa [a.over]),a.restrict _ hc,
      ← IsScalarTower.algebraMap_apply]

theorem Prolongation.family (a : Prolongation q r) (b : Prolongation r s) :
    ∃ P : Places v (fun i : ValOrbit B w => i.val) S (fun _ => L), Curve.Compatible P r := by
  choose g hg using fun i : ValOrbit B w => i.property
  have ht (i : ValOrbit B w) : ∃ t : Reduction i.val L, Prolongation r t := by
    rw [← hg i]
    refine ⟨s.along (g i),⟨fun x => ?_,fun x hx => ?_⟩⟩
    · change w (g i (algebraMap B Y x)) = _
      rw [(g i).commutes,b.over]
    · change s.red (g i (algebraMap B Y x)) = _
      rw [(g i).commutes,b.restrict x hx]
  choose t ht' using ht
  refine ⟨⟨fun i => (a.trans (ht' i)).over,q,t,fun c hc i => (a.trans (ht' i)).restrict c hc⟩,
    fun i => (ht' i).over,fun i => (ht' i).restrict,?_⟩
  intro i j
  refine ⟨⟨_,g i*j,rfl⟩,fun y => ?_⟩
  change i.val (j y) = w ((g i*j) y)
  rw [← hg i]
  rfl

end

/-! ## Lifting a cyclic motion without increasing its period -/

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
  let d : Gal(T/F) := AlgEquiv.ofCommutes δ.toRingEquiv (fun x => x.property (⟨δ,Subgroup.mem_zpowers δ⟩ : H))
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
