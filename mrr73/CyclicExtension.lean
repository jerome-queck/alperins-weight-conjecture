import TauCeti.RepresentationTheory.Induction.Clifford.Extension.Cyclic
import TauCeti.RepresentationTheory.Induction.Clifford.Extension.Conjugacy
import TauCeti.RepresentationTheory.Induction.Clifford.ProjectiveCorrespondence
import TauCeti.RepresentationTheory.Simple.FDRepClassesOver
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

open CategoryTheory TauCeti TauCeti.CliffordExtension

namespace CyclicAWC

noncomputable section

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] {N : Subgroup G} [N.Normal]

/-- A same-carrier cyclic extension in the concrete representation interface. -/
theorem exists_extension [IsAlgClosed k] [IsCyclic (G ⧸ N)]
    {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k N V) [ρ.IsIrreducible]
    (h : ∀ g : G, Nonempty (Representation.Equiv (ρ.comp (MulAut.conjNormal g).toMonoidHom) ρ)) :
    ∃ σ : Representation k G V, σ.comp N.subtype = ρ := by
  let A := FDRep.of ρ
  have hA : Representation.IsIrreducible A.ρ := (by exact inferInstance : ρ.IsIrreducible)
  have : Simple A := @FDRep.simple_of_isIrreducible _ _ _ _ A hA
  have hi : inertia A = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨e⟩ := h g
    exact mem_inertia_iff_exists_linearEquiv.mpr ⟨e.symm.toLinearEquiv, fun n x =>
      LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' n) x⟩
  exact A.exists_extension_of_isCyclic_quotient hi

variable (A : FDRep k N) [Simple A] [IsAlgClosed k]

private abbrev I := inertia A
private abbrev incl : N →* I A := Subgroup.inclusion (le_inertia A)
private abbrev InertiaRep := {σ : Representation k (I A) A // σ.comp (incl A) = A.ρ}

private theorem central_kernel :
    (groupExtension A).inl.range ≤ Subgroup.center (Carrier A) :=
  inl_range_le_center_of_surjective_algebraMap (bijective_algebraMap_end_of_simple k A).2

omit [IsAlgClosed k] in
private theorem simple_extension (σ : InertiaRep A) : Simple (FDRep.of σ.val) := by
  have hr : Representation.IsIrreducible (σ.val.comp (incl A)) := by
    rw [σ.property]
    exact FDRep.isIrreducible_of_simple A
  let forget (W : Subrepresentation σ.val) : Subrepresentation (σ.val.comp (incl A)) :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun n v hv => W.apply_mem_toSubmodule (incl A n) hv }
  have : σ.val.IsIrreducible := by
    have : Nontrivial A := (FDRep.isIrreducible_of_simple A).nontrivial
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top
                 (congrArg Subrepresentation.toSubmodule h)⟩
             eq_bot_or_eq_top := fun W => ?_ }
    rcases @eq_bot_or_eq_top _ _ _ hr (forget W) with h | h
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (congrArg (fun P : Subrepresentation (σ.val.comp (incl A)) => P.toSubmodule) h))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (congrArg (fun P : Subrepresentation (σ.val.comp (incl A)) => P.toSubmodule) h))
  exact @FDRep.simple_of_isIrreducible _ _ _ _ (FDRep.of σ.val) this

omit [IsAlgClosed k] in
private theorem extension_liesOver (σ : InertiaRep A) :
    (FDRep.of σ.val).LiesOver (incl A) A := by
  have : Nontrivial A := (FDRep.isIrreducible_of_simple A).nontrivial
  have e : A ≅ (Action.res (FGModuleCat k) (incl A)).obj (FDRep.of σ.val) := by
    refine (LinearEquiv.refl k A).toFDRepIso (X := A)
      (Y := (Action.res (FGModuleCat k) (incl A)).obj (FDRep.of σ.val)) fun n x => ?_
    exact LinearMap.congr_fun (DFunLike.congr_fun σ.property n).symm x
  exact (FDRep.liesOver_res_self (FDRep.of σ.val) (incl A)).of_iso_right e.symm

omit [Simple A] in
/-- The quotient of the inertia group admits as many multiplicative characters
as elements, provided its order is invertible in the coefficient field. -/
theorem natCard_quotient_characters [Finite (CliffordExtension.Quotient A)] [IsCyclic (CliffordExtension.Quotient A)]
    [NeZero (Nat.card (CliffordExtension.Quotient A) : k)] :
    Nat.card (CliffordExtension.Quotient A →* kˣ) = Nat.card (CliffordExtension.Quotient A) := by
  let : CommGroup (CliffordExtension.Quotient A) := IsCyclic.commGroup
  exact Nat.card_congr (IsCyclic.monoidHom_equiv_self (CliffordExtension.Quotient A) k).some.toEquiv

private theorem split_commute
    {K E Q : Type*} [Group K] [Group E] [Group Q] {S : GroupExtension K E Q}
    (h : S.inl.range ≤ Subgroup.center E) (a : K) (b : E) :
    b * S.inl a = S.inl a * b :=
  Subgroup.mem_center_iff.mp (h ⟨a, rfl⟩) b

private def splittingEquivHom
    {K E Q : Type*} [Group K] [Group E] [Group Q] {S : GroupExtension K E Q}
    (h : S.inl.range ≤ Subgroup.center E) (s : S.Splitting) :
    S.Splitting ≃ (Q →* K) := by
  let difference (t : S.Splitting) (q : Q) :=
    GroupExtension.sectionDiff t.toSection s.toSection q
  have hd (t : S.Splitting) (q : Q) : S.inl (difference t q) = t q * (s q)⁻¹ :=
    GroupExtension.inl_sectionDiff t.toSection s.toSection q
  let twist (f : Q →* K) : S.Splitting :=
    { toFun := fun q => S.inl (f q) * s q
      map_one' := by simp
      map_mul' := fun x y => by
        simp only [map_mul, mul_assoc]
        rw [← mul_assoc (s x), split_commute h (f y) (s x), mul_assoc]
      rightInverse_rightHom := fun q => by simp }
  refine ⟨fun t => { toFun := difference t
                     map_one' := S.inl_injective (by simp [hd])
                     map_mul' := fun x y => ?_ }, twist, ?_, ?_⟩
  · rename_i t
    apply S.inl_injective
    simp only [hd, map_mul, mul_inv_rev]
    calc
      t x * t y * ((s y)⁻¹ * (s x)⁻¹) = t x * (t y * (s y)⁻¹) * (s x)⁻¹ := by group
      _ = t x * S.inl (difference t y) * (s x)⁻¹ := by rw [hd]
      _ = (t x * (s x)⁻¹) * S.inl (difference t y) := by
        rw [mul_assoc, ← split_commute h (difference t y) (s x)⁻¹, ← mul_assoc]
      _ = _ := by rw [hd]
  · intro t
    apply DFunLike.ext
    intro q
    change S.inl (difference t q) * s q = t q
    rw [hd, inv_mul_cancel_right]
  · intro f
    ext q
    apply S.inl_injective
    change S.inl (difference (twist f) q) = S.inl (f q)
    rw [hd]
    change S.inl (f q) * s q * (s q)⁻¹ = S.inl (f q)
    group

open Representation TensorProduct in
/-- Above an extendible constituent, every simple inertia representation restricts
to that constituent when the inertia quotient is cyclic. -/
private theorem exists_extension_iso [IsCyclic (CliffordExtension.Quotient A)]
    (σ : InertiaRep A) (W : FDRep k (I A)) [Simple W] (hw : W.LiesOver (incl A) A) :
    ∃ τ : InertiaRep A, Nonempty (FDRep.of τ.val ≅ W) := by
  classical
  have hW : IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  let E := IntertwiningMap A.ρ (W.ρ.comp (incl A))
  obtain ⟨f, hf⟩ := hw
  let φ : E := ⟨f.hom.hom.hom, fun n => LinearMap.ext fun x => ConcreteCategory.congr_hom (f.comm n) x⟩
  have hφ : φ ≠ 0 := by
    intro hz
    apply hf
    ext x
    change φ x = (0 : W)
    rw [hz]
    rfl
  let r := (LinearMap.GeneralLinearGroup.generalLinearEquiv k A).toMonoidHom.comp σ.val.asGroupHom
  have hr : IsProjectiveInertiaExtension A r (fun _ _ => 1) := by
    refine ⟨IsProjectiveRep.of_monoidHom r, fun n x => ?_⟩
    exact LinearMap.congr_fun (DFunLike.congr_fun σ.property n) x
  have : Nontrivial E := ⟨⟨φ, 0, hφ⟩⟩
  let U : Representation k (CliffordExtension.Quotient A) E :=
    { toFun := fun q => (hr.homAction W.ρ q).toLinearMap
      map_one' := by
        rw [(hr.isProjectiveRep_homAction W.ρ).map_one]
        rfl
      map_mul' := fun q q' => LinearMap.ext fun ψ => by
        simpa using ((hr.isProjectiveRep_homAction W.ρ).mul_apply q q' ψ).symm }
  have hU : U.IsIrreducible := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top
                (congrArg Subrepresentation.toSubmodule h)⟩
             eq_bot_or_eq_top := fun P => ?_ }
    rcases hr.eq_bot_or_eq_top_of_homAction_mem W.ρ hφ P.toSubmodule
      (fun q v hv => P.apply_mem_toSubmodule q hv) with hb | ht
    · exact Or.inl (Subrepresentation.toSubmodule_injective hb)
    · exact Or.inr (Subrepresentation.toSubmodule_injective ht)
  let : IsMulCommutative (CliffordExtension.Quotient A) := by
    let : CommGroup (CliffordExtension.Quotient A) := IsCyclic.commGroup
    infer_instance
  have hdim : Module.finrank k E = 1 :=
    @IsIrreducible.finrank_eq_one_of_isMulCommutative _ _ _ _ _ _ _ U hU _ _ _
  obtain ⟨b⟩ := (finrank_eq_one_iff Unit).mp hdim
  have hspan (ψ : E) : ∃ c : k, c • b () = ψ := by
    refine ⟨b.repr ψ (), ?_⟩
    simpa only [Finset.univ_unique, Finset.sum_singleton] using b.sum_repr ψ
  let ψ := b ()
  have hψ : ψ ≠ 0 := b.ne_zero ()
  have : IsIrreducible A.ρ := FDRep.isIrreducible_of_simple A
  have hinj : Function.Injective ψ :=
    (IsIrreducible.injective_or_eq_zero ψ).resolve_right hψ
  have hmem (z : A ⊗[k] E) : hr.evalTensor W.ρ z ∈ LinearMap.range ψ.toLinearMap := by
    induction z using TensorProduct.inductionOn with
    | tmul x f =>
      obtain ⟨c, rfl⟩ := hspan f
      refine ⟨c • x, ?_⟩
      rw [hr.evalTensor_tmul]
      exact ψ.toLinearMap.map_smul c x
    | add z z' hz hz' => rw [map_add]; exact Submodule.add_mem _ hz hz'
  have hsurj : Function.Surjective ψ := by
    intro w
    obtain ⟨z, rfl⟩ := hr.evalTensor_surjective W.ρ hφ w
    exact hmem z
  let e := (ψ.ofBijective ⟨hinj, hsurj⟩).toLinearEquiv
  let τ : Representation k (I A) A := (e.symm.conjAlgEquiv k).toMonoidHom.comp W.ρ
  have hτ : τ.comp (incl A) = A.ρ := by
    ext n x
    apply e.injective
    change e (e.symm (W.ρ (incl A n) (e x))) = e (A.ρ n x)
    rw [LinearEquiv.apply_symm_apply]
    exact (IntertwiningMap.isIntertwining _ _ ψ n x).symm
  refine ⟨⟨τ, hτ⟩, ⟨e.toFDRepIso fun g x => ?_⟩⟩
  exact e.apply_symm_apply (W.ρ g (e x))

private def extensionClassEquiv [IsCyclic (CliffordExtension.Quotient A)]
    (σ : InertiaRep A) :
    (groupExtension A).Splitting ≃ SimpleFDRepClassesOver (incl A) A := by
  let C (s : (groupExtension A).Splitting) : InertiaRep A :=
    ⟨representationOfSplitting A s, representationOfSplitting_comp A s⟩
  let F (s : (groupExtension A).Splitting) : SimpleFDRepClassesOver (incl A) A :=
    SimpleFDRepClassesOver.mk (FDRep.of (C s).val)
      (hU := simple_extension A (C s)) (extension_liesOver A (C s))
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro s t h
    have := simple_extension A (C s)
    have := simple_extension A (C t)
    have hi := (SimpleFDRepClassesOver.mk_eq_mk_iff _ _
      (extension_liesOver A (C s)) (extension_liesOver A (C t))).mp h
    obtain ⟨d, hd⟩ := (FDRep.clifford_isConj_iff_nonempty_iso A s t).mpr hi
    apply DFunLike.ext
    intro q
    have he := congrFun hd q
    rw [← split_commute (central_kernel A) d (t q), mul_inv_cancel_right] at he
    exact he
  · intro y
    induction y using SimpleFDRepClassesOver.ind with
    | _ W hW hWover =>
      obtain ⟨τ, hτ⟩ := exists_extension_iso A σ W hWover
      let t := (extensionSplittingEquiv A) τ
      have he : C t = τ := (extensionSplittingEquiv A).left_inv τ
      refine ⟨t, ?_⟩
      dsimp only [F]
      have := simple_extension A (C t)
      apply (SimpleFDRepClassesOver.mk_eq_mk_iff _ _ _ _).mpr
      rw [he]
      exact hτ

/-- The fiber of the simple inertia representations above a constituent has
cardinality the order of its inertia quotient, if that order is invertible in
the algebraically closed coefficient field. -/
theorem natCard_simpleClassesOver_inertia [IsCyclic (G ⧸ N)]
    [Finite (CliffordExtension.Quotient A)] [NeZero (Nat.card (CliffordExtension.Quotient A) : k)] :
    Nat.card (SimpleFDRepClassesOver (Subgroup.inclusion (le_inertia A)) A) =
      Nat.card (CliffordExtension.Quotient A) := by
  let e := N.quotientSubgroupOfMulEquivMap (inertia A)
  have : IsCyclic (CliffordExtension.Quotient A) := isCyclic_of_injective
    ((Subgroup.subtype _).comp e.toMonoidHom) (Subtype.coe_injective.comp e.injective)
  let s : (groupExtension A).Splitting := nonempty_splitting_of_isCyclic.some
  let σ : InertiaRep A := (extensionSplittingEquiv A).symm s
  let c := Units.mapEquiv (endAlgEquivOfSimple k A).toMulEquiv
  let charEquiv : (CliffordExtension.Quotient A →* (End A)ˣ) ≃
      (CliffordExtension.Quotient A →* kˣ) := c.monoidHomCongrRightEquiv
  calc
    _ = Nat.card (CliffordExtension.Quotient A →* kˣ) :=
      Nat.card_congr ((extensionClassEquiv A σ).symm.trans
        ((splittingEquivHom (central_kernel A) s).trans charEquiv))
    _ = _ := natCard_quotient_characters A

end
end CyclicAWC

#print axioms CyclicAWC.exists_extension
#print axioms CyclicAWC.natCard_simpleClassesOver_inertia

namespace CyclicAWC
open CategoryTheory TauCeti TauCeti.CliffordExtension
universe w
variable {k G : Type w} [Field k] [Group G] {N : Subgroup G} [N.Normal]

theorem fixed_restrict [IsAlgClosed k] [IsCyclic (G ⧸ N)]
    (X : FDRep k N) [Simple X] (Y : FDRep k G) [Simple Y]
    (hi : inertia X = ⊤) (h : Y.LiesOver N.subtype X) :
    Nonempty (Representation.Equiv X.ρ (Y.ρ.comp N.subtype)) := by
  let e := N.quotientSubgroupOfMulEquivMap (inertia X)
  have : IsCyclic (CliffordExtension.Quotient X) := isCyclic_of_injective
    ((Subgroup.subtype _).comp e.toMonoidHom) (Subtype.coe_injective.comp e.injective)
  let s : (groupExtension X).Splitting := nonempty_splitting_of_isCyclic.some
  let σ : InertiaRep X := (extensionSplittingEquiv X).symm s
  let W := FDRep.of (Y.ρ.comp (inertia X).subtype)
  have hs : Function.Surjective (inertia X).subtype :=
    fun g => ⟨⟨g,by rw [hi]; trivial⟩,rfl⟩
  have : Simple W := (FDRep.simple_iff_isIrreducible _).mpr
    (((inertia X).subtype.isIrreducible_comp_surjective_iff hs Y.ρ).mpr
      (FDRep.isIrreducible_of_simple Y))
  have hw : W.LiesOver (incl X) X := by
    obtain ⟨f,hf⟩ := h
    let t : Representation.IntertwiningMap X.ρ (W.ρ.comp (incl X)) :=
      ⟨f.hom.hom.hom,fun g => LinearMap.ext fun v => ConcreteCategory.congr_hom (f.comm g) v⟩
    have ht : t ≠ 0 := by
      intro hz
      apply hf
      ext v
      change t v = (0 : W)
      rw [hz]; rfl
    have hu := FDRep.liesOver_of_intertwiningMap W (incl X) t ht
    rwa [FDRep.of_ρ_eq_self] at hu
  obtain ⟨τ,hu⟩ := exists_extension_iso X σ W hw
  obtain ⟨i⟩ := nonempty_fdRepIso_iff.mp hu
  rw [← τ.property]
  exact ⟨Representation.Equiv.mk i.toLinearEquiv
    (fun n => i.toIntertwiningMap.isIntertwining' (incl X n))⟩
end CyclicAWC
