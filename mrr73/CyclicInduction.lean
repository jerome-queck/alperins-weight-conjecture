/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Modified for modular representations with invertible subgroup index. -/
import TauCeti.RepresentationTheory.Induction.Clifford.Correspondence
import TauCeti.RepresentationTheory.Semisimple.Restriction
import TauCeti.RepresentationTheory.Simple.FDRepClassesOver

open CategoryTheory TauCeti
open Representation (IntertwiningMap)
universe u

namespace FDRep
variable {k G : Type u} [Field k] [Group G] {N : Subgroup G} [N.Normal]

private theorem semisimple_restrict_inertia (V : FDRep k N) (B : FDRep k (inertia V))
    [Simple B] :
    Representation.IsSemisimpleRepresentation (B.ρ.comp (Subgroup.inclusion (le_inertia V))) := by
  let := isIrreducible_of_simple B
  exact Representation.isSemisimpleRepresentation_comp_inclusion (le_inertia V) B.ρ

private theorem semisimple_restrict_inertia_twist (V : FDRep k N) (B : FDRep k (inertia V))
    [Simple B] (s : G) :
    Representation.IsSemisimpleRepresentation ((B.ρ.comp (Subgroup.inclusion (le_inertia V))).comp
      (MulAut.conjNormal s).toMonoidHom) :=
  ((MulAut.conjNormal s).toMonoidHom.isSemisimpleRepresentation_comp_surjective_iff
    (MulAut.conjNormal s).surjective _).mpr (semisimple_restrict_inertia V B)

theorem retract_of_injective_of_semisimple {k G X Y : Type*} [Field k] [Group G]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    {ρ : Representation k G X} {σ : Representation k G Y}
    [σ.IsSemisimpleRepresentation] (f : IntertwiningMap ρ σ) (hf : Function.Injective f) :
    ∃ p : IntertwiningMap σ ρ, p.comp f = IntertwiningMap.id ρ := by
  obtain ⟨P, hP, hcomm⟩ := f.range.exists_equivariant_projection
  let q : IntertwiningMap σ f.range.toRepresentation :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ P fun g v =>
      Subtype.ext (hcomm g v)
  let e := LinearEquiv.ofInjective f.toLinearMap hf
  let e' : ρ.Equiv f.range.toRepresentation :=
    Representation.Equiv.mk e (fun g => LinearMap.ext fun v =>
      Subtype.ext (IntertwiningMap.isIntertwining _ _ f g v))
  refine ⟨e'.symm.toIntertwiningMap.comp q, IntertwiningMap.ext (LinearMap.ext fun v => ?_)⟩
  change e.symm (P (f v)) = v
  exact (congrArg e.symm (hP (e v))).trans (e.symm_apply_apply v)

private theorem mem_inertia_of_intertwiningMap_conj_ne_zero_modular
    {V : FDRep k N} [Simple V] {B : FDRep k (inertia V)} [Simple B]
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V) {s : G}
    (h : IntertwiningMap V.ρ ((B.ρ.comp (Subgroup.inclusion (le_inertia V))).comp
      (MulAut.conjNormal s⁻¹).toMonoidHom)) (hh : h ≠ 0) : s ∈ inertia V := by
  have hV := FDRep.isIrreducible_of_simple V
  have := hV.nontrivial
  let := semisimple_restrict_inertia_twist V B s⁻¹
  obtain ⟨p, hp⟩ := retract_of_injective_of_semisimple h
    ((hV.injective_or_eq_zero h).resolve_right hh)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hp0 : p.toLinearMap ≠ 0 := fun hzero => hv <| by
    have hpv := DFunLike.congr_fun hp v
    rwa [IntertwiningMap.comp_apply, IntertwiningMap.id_apply,
      ← IntertwiningMap.toLinearMap_apply, hzero, eq_comm] at hpv
  obtain ⟨gB, hgB⟩ :=
    not_forall.mp (mt (linearMap_eq_zero_of_comp_intertwiningMap_eq_zero V B hB _) hp0)
  exact (inertia V).inv_mem_iff.mp (p.inv_mem_inertia_of_comp_ne_zero gB hgB)

/-- **Off-inertia Mackey terms vanish.** If `A` and `B` are irreducible representations of the
inertia group of `V`, both lying over `V`, then an intertwiner from the relevant restriction of
`A` to the Mackey conjugate of `B` is zero whenever the representative is outside `inertia V`. -/
theorem subsingleton_hom_res_mackeyToH_of_not_mem_inertia_modular
    (V : FDRep k N) [Simple V]
    (A B : FDRep k (inertia V)) [Simple A] [Simple B]
    (hA : A.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    {s : G} (hs : s ∉ inertia V) :
    Subsingleton
      (Subgroup.resFDRep ((mackeySubgroup s (inertia V) (inertia V)).subgroupOf (inertia V)) A ⟶
        (Action.res (FGModuleCat k) (mackeyToH s (inertia V) (inertia V))).obj B) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  suffices φ.hom.hom.hom = 0 from Action.Hom.ext (FGModuleCat.hom_ext this)
  -- `Subgroup.resFDRep` and `Action.res` keep the carriers of `A` and `B`, so `φ` is a linear map
  -- `A → B`.
  let f : A →ₗ[k] B := φ.hom.hom.hom
  refine linearMap_eq_zero_of_comp_intertwiningMap_eq_zero V A hA f fun g => ?_
  by_contra hg
  -- On `N`, `f` intertwines `Res_N A` with the conjugate by `s⁻¹` of `Res_N B`.
  have hf (n : N) (a : A) : f (A.ρ (Subgroup.inclusion (le_inertia V) n) a) =
      B.ρ (Subgroup.inclusion (le_inertia V) (MulAut.conjNormal s⁻¹ n)) (f a) :=
    mackey_hom_apply_inclusion φ n a
  let h : IntertwiningMap V.ρ ((B.ρ.comp (Subgroup.inclusion (le_inertia V))).comp
      (MulAut.conjNormal s⁻¹).toMonoidHom) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ (f ∘ₗ g.toLinearMap) fun n v => by
      simp [IntertwiningMap.isIntertwining, hf]
  exact hs (mem_inertia_of_intertwiningMap_conj_ne_zero_modular hB h fun hzero =>
    hg (LinearMap.ext fun v => DFunLike.congr_fun hzero v))


/-- Restriction to the normal subgroup of the induced representation is semisimple. -/
theorem isSemisimpleRepresentation_res_indFDRep_inertia_modular
    [Finite G] (V : FDRep k N) (U : FDRep k (inertia V)) [Simple U] :
    Representation.IsSemisimpleRepresentation ((indFDRep U).ρ.comp N.subtype) := by
  let ρ := Representation.ind (inertia V).subtype U.ρ
  let f (s : G) : IntertwiningMap
      ((U.ρ.comp (Subgroup.inclusion (le_inertia V))).comp (MulAut.conjNormal s).toMonoidHom)
      (ρ.comp N.subtype) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (Representation.IndV.mk (inertia V).subtype U.ρ s) fun n v =>
        LinearMap.congr_fun (Representation.indV_mk_comp_conjNormal U.ρ (le_inertia V) s n) v
  have hraw : Representation.IsSemisimpleRepresentation (ρ.comp N.subtype) :=
    Representation.isSemisimpleRepresentation_of_iSup_eq_top
      (σ := fun s : G => (f s).range)
      (fun s => by
        let := semisimple_restrict_inertia_twist V U s
        exact (f s).isSemisimpleRepresentation_range)
      (Representation.iSup_range_indV_mk_eq_top (inertia V).subtype U.ρ)
  exact ((indFDRepForgetEquiv U).res N.subtype).isSemisimpleRepresentation_iff.mpr hraw

/-- Induction from the inertia group preserves intertwiner dimensions over the chosen constituent. -/
theorem finrank_hom_indFDRep_inertia_modular [Finite G]
    (V : FDRep k N) [Simple V] (A B : FDRep k (inertia V)) [Simple A] [Simple B]
    (hA : A.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V) :
    Module.finrank k (indFDRep A ⟶ indFDRep B) = Module.finrank k (A ⟶ B) := by
  classical
  let _ := Fintype.ofFinite
    (DoubleCoset.Quotient (inertia V : Set G) (inertia V : Set G))
  have hterm (D : DoubleCoset.Quotient (inertia V : Set G) (inertia V : Set G)) :
      Module.finrank k
          (Subgroup.resFDRep
            ((mackeySubgroup D.out (inertia V) (inertia V)).subgroupOf (inertia V)) A ⟶
            (Action.res (FGModuleCat k)
              (mackeyToH D.out (inertia V) (inertia V))).obj B) = if D = DoubleCoset.mk (inertia V) (inertia V) 1 then
        Module.finrank k (A ⟶ B) else 0 := by
    by_cases hs : D.out ∈ inertia V
    · have hD := (DoubleCoset.out_eq' D).symm.trans
          ((doubleCosetMk_eq_mk_one_iff_mem (inertia V) D.out).mpr hs)
      have hchange := finrank_hom_res_mackeyToH_mul_left_mul_right A B hs
          (one_mem (inertia V)) 1
      have hrepresentative : D.out * 1 * 1 = D.out := by simp
      rw [hrepresentative] at hchange
      simp only [hD, ite_true]
      rw [hchange, finrank_hom_res_mackeyToH_one]
    · have hD : D ≠ DoubleCoset.mk (inertia V) (inertia V) 1 := fun h =>
        hs ((doubleCosetMk_eq_mk_one_iff_mem (inertia V) D.out).mp
          ((DoubleCoset.out_eq' D).trans h))
      let _ := subsingleton_hom_res_mackeyToH_of_not_mem_inertia_modular V A B hA hB hs
      simp only [hD, ite_false, Module.finrank_zero_of_subsingleton]
  rw [finrank_hom_indFDRep_mackey A B]
  simp [hterm]

/-- Induction from the inertia group preserves simplicity at invertible normal-subgroup index. -/
theorem simple_indFDRep_of_inertia_modular [Finite G] [IsAlgClosed k] [NeZero (N.index : k)]
    (V : FDRep k N) [Simple V] (U : FDRep k (inertia V)) [Simple U]
    (hU : U.LiesOver (Subgroup.inclusion (le_inertia V)) V) : Simple (indFDRep U) := by
  let := isSemisimpleRepresentation_res_indFDRep_inertia_modular V U
  let hss := Representation.isSemisimpleRepresentation_of_comp_subtype (indFDRep U).ρ N
  let hss' : Representation.IsSemisimpleRepresentation
      ((forget₂ (FDRep k G) (Rep k G)).obj (indFDRep U)).ρ := by
    rw [FDRep.forget₂_ρ]
    exact hss
  let e := (FDRep.forget₂HomLinearEquiv (indFDRep U) (indFDRep U)).symm.trans
    (Rep.homLinearEquiv _ _)
  have h := (finrank_hom_indFDRep_inertia_modular V U U hU hU).trans
    (finrank_endomorphism_simple_eq_one k U)
  apply (FDRep.simple_iff_isIrreducible _).mpr
  rw [← FDRep.forget₂_ρ]
  exact @Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    _ _ _ _ _ _ _ _ hss' (e.finrank_eq.symm.trans h)

theorem nonempty_iso_of_liesOver_inertia_of_nonempty_iso_indFDRep_modular
    [Finite G]
    (V : FDRep k N) [Simple V] (A B : FDRep k (inertia V)) [Simple A] [Simple B]
    (hA : A.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hB : B.LiesOver (Subgroup.inclusion (le_inertia V)) V)
    (hInd : Nonempty (indFDRep A ≅ indFDRep B)) : Nonempty (A ≅ B) := by
  by_contra hAB
  have hzero := (finrank_hom_indFDRep_inertia_modular V A B hA hB).trans
    (finrank_hom_simple_simple_eq_zero_of_not_iso k fun e ↦ hAB ⟨e⟩)
  obtain ⟨e⟩ := hInd
  have he : e.hom ≠ 0 := by
    obtain ⟨x, hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show
      0 < Module.finrank k (indFDRep A) by
        rw [finrank_indFDRep]
        exact Nat.mul_pos (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (by
          let _ : Nontrivial A :=
            _root_.Representation.IsIrreducible.nontrivial (FDRep.isIrreducible_of_simple A)
          exact Module.finrank_pos_iff.mpr inferInstance))
    intro he
    have hid : 𝟙 (indFDRep A) = 0 := by
      rw [← e.hom_inv_id]
      simp [he]
    have hxzero := congrArg (fun f : indFDRep A ⟶ indFDRep A => f.hom.hom x) hid
    exact hx (by simpa using hxzero)
  exact he ((Module.finrank_zero_iff.mp hzero).elim e.hom 0)



private theorem nonzero_section_of_surjective_of_semisimple {k G X Y : Type*} [Field k] [Group G]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y] [Nontrivial Y]
    {ρ : Representation k G X} {σ : Representation k G Y}
    [ρ.IsSemisimpleRepresentation] (f : IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    ∃ p : IntertwiningMap σ ρ, p ≠ 0 := by
  classical
  obtain ⟨C, hC⟩ := exists_isCompl (f.ker)
  have hC' := (Subrepresentation.isCompl_toSubmodule).mpr hC
  let i : IntertwiningMap C.toRepresentation ρ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ C.toSubmodule.subtype fun _ _ => rfl
  let g := f.comp i
  have hg : Function.Bijective g := by
    constructor
    · apply (LinearMap.ker_eq_bot.mp ?_ : Function.Injective g)
      apply eq_bot_iff.mpr
      intro x hx
      change f x = 0 at hx
      have hx' : (x : X) ∈ (f.ker).toSubmodule ⊓ C.toSubmodule := ⟨hx, x.property⟩
      have hz : (x : X) = 0 := by
        rw [hC'.disjoint.eq_bot] at hx'
        exact hx'
      exact Subtype.ext hz
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
        (show x ∈ (f.ker).toSubmodule ⊔ C.toSubmodule by rw [hC'.sup_eq_top]; trivial)
      refine ⟨⟨v, hv⟩, ?_⟩
      change f v = f (u + v)
      change f u = 0 at hu
      rw [map_add, hu, zero_add]
  let e : C.toRepresentation.Equiv σ := Representation.Equiv.mk
    (LinearEquiv.ofBijective g.toLinearMap hg) (fun n => g.isIntertwining' n)
  refine ⟨i.comp e.symm.toIntertwiningMap, ?_⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  intro hz
  have h0 := DFunLike.congr_fun hz y
  change (e.symm y : X) = 0 at h0
  exact hy (by simpa using congrArg e (show e.symm y = 0 from Subtype.ext h0))

/-- Every simple above the constituent is induced from a simple of its inertia subgroup. -/
theorem exists_simple_liesOver_inertia_nonempty_iso_indFDRep_modular
    [Finite G] [IsAlgClosed k] [NeZero (N.index : k)]
    (V : FDRep k N) [Simple V] (W : FDRep k G) [Simple W]
    (hW : W.LiesOver N.subtype V) :
    ∃ (U : FDRep k (inertia V)) (_ : Simple U),
      U.LiesOver (Subgroup.inclusion (le_inertia V)) V ∧ Nonempty (indFDRep U ≅ W) := by
  classical
  let ρ := W.ρ.comp N.subtype
  let τ := W.ρ.comp (inertia V).subtype
  let := isIrreducible_of_simple W
  let := isIrreducible_of_simple V
  let : Nontrivial V := Representation.IsIrreducible.nontrivial (isIrreducible_of_simple V)
  let : Representation.IsSemisimpleRepresentation ρ :=
    Representation.isSemisimpleRepresentation_comp_subtype_of_isIrreducible W.ρ
  let : NeZero ((N.subgroupOf (inertia V)).index : k) := ⟨by
    have h := congrArg (fun i : ℕ => (i : k)) (N.relIndex_mul_index (le_inertia V))
    push_cast at h
    change ((N.subgroupOf (inertia V)).index : k) * ((inertia V).index : k) = (N.index : k) at h
    exact (mul_ne_zero_iff.mp (h.trans_ne (NeZero.ne _))).1⟩
  have hτ : Representation.IsSemisimpleRepresentation τ :=
    Representation.isSemisimpleRepresentation_comp_subtype_of_normal_le W.ρ (le_inertia V)
  obtain ⟨f, hf⟩ := liesOver_iff.mp hW
  let f' : IntertwiningMap V.ρ ρ := ((FDRep.forget₂HomLinearEquiv _ _).symm f).hom
  have hf' : f' ≠ 0 := by
    intro hz
    apply hf
    ext v
    exact DFunLike.congr_fun hz v
  obtain ⟨p, hp⟩ := retract_of_injective_of_semisimple f'
    ((Representation.IsIrreducible.injective_or_eq_zero f').resolve_right hf')
  have hp' : p ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    intro h
    have hv' := DFunLike.congr_fun hp v
    exact hv (by simpa [h] using hv'.symm)
  obtain ⟨S, hS⟩ : ∃ S : {S : Subrepresentation τ // IsAtom S},
      ¬ S.val.toSubmodule ≤ LinearMap.ker p.toLinearMap := by
    by_contra! hn
    have hz := iSup_le hn
    rw [Representation.isSemisimpleRepresentation_iff_iSup_atoms_eq_top.mp hτ, top_le_iff] at hz
    exact hp' (IntertwiningMap.ext (LinearMap.ker_eq_top.mp hz))
  let U := FDRep.of S.val.toRepresentation
  have hU : Simple U := (FDRep.simple_iff_isIrreducible _).mpr
    (by simpa only [U, FDRep.of_ρ'] using Representation.isIrreducible_toRepresentation_of_isAtom S.property)
  let i : IntertwiningMap U.ρ τ :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ S.val.toSubmodule.subtype fun _ _ => rfl
  let pU := p.comp (i.res (Subgroup.inclusion (le_inertia V)))
  have hpU : pU ≠ 0 := by
    intro hz
    apply hS
    intro v hv
    exact DFunLike.congr_fun hz (⟨v, hv⟩ : U)
  let := semisimple_restrict_inertia V U
  obtain ⟨q, hq⟩ := nonzero_section_of_surjective_of_semisimple pU
    ((Representation.IsIrreducible.surjective_or_eq_zero pU).resolve_right hpU)
  have hlies : U.LiesOver (Subgroup.inclusion (le_inertia V)) V := by
    obtain ⟨e⟩ : Nonempty (FDRep.of V.ρ ≅ V) := ⟨Iso.refl _⟩
    exact (U.liesOver_of_intertwiningMap _ q hq).of_iso_right e
  have hi : i ≠ 0 := fun hz => hpU (by
    ext v
    change p (i v) = 0
    simp [hz])
  let i' : U ⟶ Subgroup.resFDRep (inertia V) W :=
    (FDRep.forget₂HomLinearEquiv _ _) (Rep.ofHom i)
  have hi' : i' ≠ 0 := by
    intro hz
    apply hi
    ext v
    exact ConcreteCategory.congr_hom hz v
  have hdim : Module.finrank k (U ⟶ Subgroup.resFDRep (inertia V) W) ≠ 0 :=
    fun hz => hi' (@Subsingleton.elim _ (Module.finrank_zero_iff.mp hz) i' 0)
  rw [← FDRep.finrank_hom_indFDRep] at hdim
  let := simple_indFDRep_of_inertia_modular V U hlies
  exact ⟨U, hU, hlies, by
    by_contra he
    exact hdim (finrank_hom_simple_simple_eq_zero_of_not_iso k fun e => he ⟨e⟩)⟩

variable [Finite G] [IsAlgClosed k] [NeZero (N.index : k)]

/-- **Induction from the inertia group, on isomorphism classes.**  It is well defined because
induction carries isomorphic representations to isomorphic ones, and it lands in the classes over
`V` because induction preserves both irreducibility and lying over `V`. -/
noncomputable def indSimpleFDRepClassesOverModular (V : FDRep k N) [Simple V] :
    SimpleFDRepClassesOver (Subgroup.inclusion (le_inertia V)) V →
      SimpleFDRepClassesOver N.subtype V :=
  SimpleFDRepClassesOver.lift
    (fun U _ h ↦ SimpleFDRepClassesOver.mk (indFDRep U)
      (hU := simple_indFDRep_of_inertia_modular V U h) (liesOver_indFDRep_of_inertia V U h))
    fun U U' _ _ h h' e ↦
      let _ := simple_indFDRep_of_inertia_modular V U h
      let _ := simple_indFDRep_of_inertia_modular V U' h'
      (SimpleFDRepClassesOver.mk_eq_mk_iff (indFDRep U) (indFDRep U')
        (liesOver_indFDRep_of_inertia V U h) (liesOver_indFDRep_of_inertia V U' h')).mpr
        (e.elim nonempty_iso_indFDRep)

@[simp]
theorem indSimpleFDRepClassesOverModular_mk (V : FDRep k N) [Simple V] (U : FDRep k (inertia V))
    [Simple U] (h : U.LiesOver (Subgroup.inclusion (le_inertia V)) V) :
    indSimpleFDRepClassesOverModular V (SimpleFDRepClassesOver.mk U h) =
      SimpleFDRepClassesOver.mk (indFDRep U) (hU := simple_indFDRep_of_inertia_modular V U h)
        (liesOver_indFDRep_of_inertia V U h) :=
  SimpleFDRepClassesOver.lift_mk U h

/-- **Induction from the inertia group is injective on the classes over `V`.** -/
theorem indSimpleFDRepClassesOverModular_injective (V : FDRep k N) [Simple V] :
    Function.Injective (indSimpleFDRepClassesOverModular V) := by
  intro a
  induction a using SimpleFDRepClassesOver.ind with
  | _ A hA hliesA =>
  intro b
  induction b using SimpleFDRepClassesOver.ind with
  | _ B hB hliesB =>
  intro hab
  rw [indSimpleFDRepClassesOverModular_mk, indSimpleFDRepClassesOverModular_mk,
    SimpleFDRepClassesOver.mk_eq_mk_iff] at hab
  exact (SimpleFDRepClassesOver.mk_eq_mk_iff A B hliesA hliesB).mpr
    (nonempty_iso_of_liesOver_inertia_of_nonempty_iso_indFDRep_modular V A B hliesA hliesB hab)

/-- **Induction from the inertia group is surjective on the classes over `V`.** -/
theorem indSimpleFDRepClassesOverModular_surjective (V : FDRep k N) [Simple V] :
    Function.Surjective (indSimpleFDRepClassesOverModular V) := by
  intro c
  induction c using SimpleFDRepClassesOver.ind with
  | _ W hW hliesW =>
  obtain ⟨U, hU, hUlies, he⟩ :=
    exists_simple_liesOver_inertia_nonempty_iso_indFDRep_modular V W hliesW
  let _ := simple_indFDRep_of_inertia_modular V U hUlies
  exact ⟨SimpleFDRepClassesOver.mk U (hU := hU) hUlies,
    (indSimpleFDRepClassesOverModular_mk V U hUlies).trans
      ((SimpleFDRepClassesOver.mk_eq_mk_iff (indFDRep U) W
        (liesOver_indFDRep_of_inertia V U hUlies) hliesW).mpr he)⟩

/-- **The Clifford correspondence.**  Let `N` be a normal subgroup of a finite group `G` and let
`V` be an irreducible representation of `N` over an algebraically closed field in which the index of the normal subgroup is invertible.  Induction from the inertia group `T = inertia V` is a bijection

`Irr(T ∣ V) ≃ Irr(G ∣ V)`

from the isomorphism classes of the irreducible representations of `T` lying over `V` onto the
isomorphism classes of the irreducible representations of `G` lying over `V`.  This reduces the
classification of the irreducibles of `G` over `V` to the same classification for `T`, a group in
which the isomorphism class of `V` is stable under conjugation. -/
noncomputable def cliffordCorrespondenceModular (V : FDRep k N) [Simple V] :
    SimpleFDRepClassesOver (Subgroup.inclusion (le_inertia V)) V ≃
      SimpleFDRepClassesOver N.subtype V :=
  Equiv.ofBijective (indSimpleFDRepClassesOverModular V)
    ⟨indSimpleFDRepClassesOverModular_injective V, indSimpleFDRepClassesOverModular_surjective V⟩

@[simp]
theorem cliffordCorrespondenceModular_apply (V : FDRep k N) [Simple V]
    (a : SimpleFDRepClassesOver (Subgroup.inclusion (le_inertia V)) V) :
    cliffordCorrespondenceModular V a = indSimpleFDRepClassesOverModular V a :=
  (rfl)

end FDRep

#print axioms FDRep.cliffordCorrespondenceModular
