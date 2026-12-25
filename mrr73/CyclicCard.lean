import CyclicAction
import CyclicConj
import CyclicBridge
import CyclicExtension
import CyclicInduction

noncomputable section

namespace AWC.Cyclic.Over

open CategoryTheory TauCeti Subgroup

universe u
variable {G H A k : Type u} [Group G] [Group H] [Group A] [Field k]
variable [Finite G] [Finite H]
variable (e : Over G H A)

private instance : e.inc.range.Normal := by
  rw [e.exact]
  infer_instance

private abbrev rangeEquiv : G ≃* e.inc.range := MonoidHom.ofInjective e.inj

private def rangeRep (X : SimpleClass k G) : FDRep k e.inc.range :=
  FDRep.of (X.out.inflate (rangeEquiv e).symm.toMonoidHom (rangeEquiv e).symm.surjective).ρ

private instance (X : SimpleClass k G) : Simple (rangeRep e X) :=
  (FDRep.simple_iff_isIrreducible _).mpr
    (X.out.inflate (rangeEquiv e).symm.toMonoidHom (rangeEquiv e).symm.surjective).irr

omit [Finite G] [Finite H] in
private theorem symm_range_conj (h : H) (g : G) :
    (rangeEquiv e).symm (MulAut.conjNormal h (rangeEquiv e g)) = e.conj h g := by
  apply e.inj
  rw [e.conj_spec]
  change ((rangeEquiv e ((rangeEquiv e).symm
    (MulAut.conjNormal h (rangeEquiv e g)))) : H) = _
  rw [MulEquiv.apply_symm_apply, MulAut.conjNormal_apply]
  rfl

omit [Finite G] in
private theorem inertia_eq_stabilizer (X : SimpleClass k G) :
    letI := simpleAction (k := k) e.conj
    inertia (rangeRep e X) = MulAction.stabilizer H X := by
  let := simpleAction (k := k) e.conj
  ext h
  rw [mem_inertia_iff_exists_linearEquiv]
  change (∃ t : M X ≃ₗ[k] M X, ∀ n x, _) ↔ h • X = X
  let T := X.out.inflate (e.conj h⁻¹).toMonoidHom (e.conj h⁻¹).surjective
  have hcls : h • X = T.cls := by
    conv_lhs => rw [← (Quotient.out_eq X : X.out.cls = X)]
    rfl
  have hx : T.cls = X ↔ Nonempty (T.ρ.Equiv X.out.ρ) := by
    rw [← Irrep.cls_eq_iff, show X.out.cls = X from Quotient.out_eq X]
  rw [hcls, hx]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨Representation.Equiv.mk t (fun g => LinearMap.ext fun x => ?_)⟩
    have ha := ht (MulAut.conjNormal h⁻¹ (rangeEquiv e g)) x
    change t (X.out.ρ (e.conj h⁻¹ g) x) = X.out.ρ g (t x)
    change t (X.out.ρ ((rangeEquiv e).symm (MulAut.conjNormal h⁻¹ (rangeEquiv e g))) x) =
      X.out.ρ ((rangeEquiv e).symm
        (MulAut.conjNormal h (MulAut.conjNormal h⁻¹ (rangeEquiv e g)))) (t x) at ha
    simpa only [e.symm_range_conj, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      MulAut.one_apply, MulEquiv.symm_apply_apply] using ha
  · rintro ⟨t⟩
    refine ⟨t.toLinearEquiv, fun n x => ?_⟩
    obtain ⟨g, rfl⟩ := (rangeEquiv e).surjective n
    have ha := LinearMap.congr_fun (t.toIntertwiningMap.isIntertwining' (e.conj h g)) x
    change t (X.out.ρ (e.conj h⁻¹ (e.conj h g)) x) = X.out.ρ (e.conj h g) (t x) at ha
    change t (X.out.ρ ((rangeEquiv e).symm (rangeEquiv e g)) x) =
      X.out.ρ ((rangeEquiv e).symm (MulAut.conjNormal h (rangeEquiv e g))) (t x)
    simpa only [e.symm_range_conj, ← MulAut.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, MulAut.one_apply, MulEquiv.symm_apply_apply] using ha

private theorem liesOver_range_iff (X : SimpleClass k G) (W : FDRep k H) :
    W.LiesOver e.inc (fd X) ↔ W.LiesOver (e.inc.range).subtype (rangeRep e X) := by
  constructor
  · rintro ⟨f, hf⟩
    let t : _root_.Representation.IntertwiningMap (rangeRep e X).ρ (W.ρ.comp (e.inc.range).subtype) :=
      ⟨f.hom.hom.hom, fun n => LinearMap.ext fun x => by
        obtain ⟨g, rfl⟩ := (rangeEquiv e).surjective n
        change (f.hom.hom.hom (X.out.ρ ((rangeEquiv e).symm (rangeEquiv e g)) x) : W) =
          W.ρ (e.inc g) (f.hom.hom.hom x)
        rw [MulEquiv.symm_apply_apply]
        exact ConcreteCategory.congr_hom (f.comm g) x⟩
    have hn : t ≠ 0 := by
      intro hz
      apply hf
      ext x
      change t x = (0 : W)
      rw [hz]
      rfl
    have h := FDRep.liesOver_of_intertwiningMap W (e.inc.range).subtype t hn
    rwa [FDRep.of_ρ_eq_self] at h
  · rintro ⟨f, hf⟩
    let t : _root_.Representation.IntertwiningMap (fd X).ρ (W.ρ.comp e.inc) :=
      ⟨f.hom.hom.hom, fun g => LinearMap.ext fun x => by
        have h := ConcreteCategory.congr_hom (f.comm (rangeEquiv e g)) x
        change (f.hom.hom.hom (X.out.ρ ((rangeEquiv e).symm (rangeEquiv e g)) x) : W) =
          W.ρ (e.inc g) (f.hom.hom.hom x) at h
        rwa [MulEquiv.symm_apply_apply] at h⟩
    have hn : t ≠ 0 := by
      intro hz
      apply hf
      ext x
      change t x = (0 : W)
      rw [hz]
      rfl
    have h := FDRep.liesOver_of_intertwiningMap W e.inc t hn
    rwa [FDRep.of_ρ_eq_self] at h

private def aboveRangeEquiv (X : SimpleClass k G) :
    SimpleFDRepClassesOver e.inc (fd X) ≃
      SimpleFDRepClassesOver (e.inc.range).subtype (rangeRep e X) where
  toFun := SimpleFDRepClassesOver.lift
    (fun W _ h => SimpleFDRepClassesOver.mk W ((e.liesOver_range_iff X W).mp h))
    (fun W Z _ _ _ _ h => (SimpleFDRepClassesOver.mk_eq_mk_iff W Z _ _).mpr h)
  invFun := SimpleFDRepClassesOver.lift
    (fun W _ h => SimpleFDRepClassesOver.mk W ((e.liesOver_range_iff X W).mpr h))
    (fun W Z _ _ _ _ h => (SimpleFDRepClassesOver.mk_eq_mk_iff W Z _ _).mpr h)
  left_inv c := by
    induction c using SimpleFDRepClassesOver.ind
    simp only [SimpleFDRepClassesOver.lift_mk]
  right_inv c := by
    induction c using SimpleFDRepClassesOver.ind
    simp only [SimpleFDRepClassesOver.lift_mk]

omit [Finite G] [Finite H] in
private def quotientRangeEquiv (T : Subgroup H) :
    (T ⧸ e.inc.range.subgroupOf T) ≃* T.map e.proj := by
  let f := e.proj.comp T.subtype
  have hk : e.inc.range.subgroupOf T = f.ker := by
    rw [e.exact, Subgroup.subgroupOf, MonoidHom.comap_ker]
  have hr : f.range = T.map e.proj := by
    simp [f, MonoidHom.range_comp, Subgroup.range_subtype]
  exact (QuotientGroup.quotientMulEquivOfEq hk).trans
    ((QuotientGroup.quotientKerEquivRange f).trans (MulEquiv.subgroupCongr hr))

omit [Finite G] [Finite H] in
private def ambientQuotientEquiv : (H ⧸ e.inc.range) ≃* e.proj.range :=
  (QuotientGroup.quotientMulEquivOfEq e.exact).trans
    (QuotientGroup.quotientKerEquivRange e.proj)

/-- The number of simple ambient representations above one constituent equals
the order of the image of its stabilizer in the acting quotient. -/
theorem card_above {p : ℕ} [Finite A] [IsCyclic A] [Fact p.Prime]
    [CharP k p] [IsAlgClosed k] (hp : ¬ p ∣ Nat.card A) (X : SimpleClass k G) :
    letI := simpleAction (k := k) e.conj
    Nat.card {Y : SimpleClass k H // e.Above X Y} =
      Nat.card ((MulAction.stabilizer H X).map e.proj) := by
  let := simpleAction (k := k) e.conj
  let Y := rangeRep e X
  let t := ambientQuotientEquiv e
  have : IsCyclic (H ⧸ e.inc.range) :=
    isCyclic_of_injective (e.proj.range.subtype.comp t.toMonoidHom)
      (Subtype.coe_injective.comp t.injective)
  have hcard (B : Subgroup A) : (Nat.card B : k) ≠ 0 := by
    intro h
    exact hp (((CharP.cast_eq_zero_iff k p _).mp h).trans B.card_subgroup_dvd_card)
  have : NeZero (e.inc.range.index : k) := ⟨by
    rw [Subgroup.index_eq_card, Nat.card_congr t.toEquiv]
    exact hcard e.proj.range⟩
  let q := quotientRangeEquiv e (inertia Y)
  have : NeZero (Nat.card (CliffordExtension.Quotient Y) : k) := ⟨by
    rw [Nat.card_congr q.toEquiv]
    exact hcard ((inertia Y).map e.proj)⟩
  calc
    _ = Nat.card (SimpleFDRepClassesOver (Subgroup.inclusion (le_inertia Y)) Y) :=
      Nat.card_congr ((e.aboveEquiv X).trans
        ((aboveRangeEquiv e X).trans (FDRep.cliffordCorrespondenceModular Y).symm))
    _ = Nat.card (CliffordExtension.Quotient Y) := CyclicAWC.natCard_simpleClassesOver_inertia Y
    _ = Nat.card ((inertia Y).map e.proj) := Nat.card_congr q.toEquiv
    _ = _ := by rw [inertia_eq_stabilizer e X]

end AWC.Cyclic.Over

#print axioms AWC.Cyclic.Over.card_above

namespace AWC.Cyclic.Over
open TauCeti Subgroup
universe v
variable {G H A k : Type v} [Group G] [Group H] [Group A] [Field k]
variable (e : Over G H A)

def Extends (X : SimpleClass k G) (Y : SimpleClass k H) : Prop :=
  Nonempty (Representation.Equiv X.out.ρ (Y.out.ρ.comp e.inc))

theorem fixed_extension [Finite G] [Finite H] [IsAlgClosed k] [IsCyclic A]
    {X : SimpleClass k G} {Y : SimpleClass k H} (h : e.Above X Y)
    (hi : letI := simpleAction (k := k) e.conj; ∀ a : H, a • X = X) :
    e.Extends X Y := by
  let := simpleAction (k := k) e.conj
  let t := ambientQuotientEquiv e
  have : IsCyclic (H ⧸ e.inc.range) :=
    isCyclic_of_injective (e.proj.range.subtype.comp t.toMonoidHom)
      (Subtype.coe_injective.comp t.injective)
  have ht : inertia (rangeRep e X) = ⊤ := by
    rw [inertia_eq_stabilizer]
    exact top_unique (fun a _ => hi a)
  obtain ⟨i⟩ := CyclicAWC.fixed_restrict (rangeRep e X) (fd Y) ht
    ((e.liesOver_range_iff _ _).mp (e.above_iff.mp h))
  refine ⟨Representation.Equiv.mk i.toLinearEquiv (fun g => LinearMap.ext fun x => ?_)⟩
  have hg := LinearMap.congr_fun (i.toIntertwiningMap.isIntertwining' (rangeEquiv e g)) x
  change i (X.out.ρ ((rangeEquiv e).symm (rangeEquiv e g)) x) = Y.out.ρ (e.inc g) (i x) at hg
  rw [MulEquiv.symm_apply_apply] at hg
  exact hg
end AWC.Cyclic.Over
