-- Copyright (c) 2026 AWC contributors. Released under Apache 2.0.
module

public import Block.Local
public import AWC.Cyclic
public import TauCeti.RepresentationTheory.GroupAlgebra.Brauer.Correspondent
public import AWC.Transfer

/-! # Brauer projection and coefficient restriction -/

@[expose] public section
noncomputable section
namespace AWC.Block
open Function MonoidAlgebra Subgroup
open scoped MonoidAlgebra Classical
universe u

section
variable {p : ℕ} {k G : Type u} [Field k] [Group G]
    {P H : Subgroup G} {a b : k[G]}

abbrev C (P : Subgroup G) := centralizer (P : Set G)

def project (P : Subgroup G) (a : k[G]) : k[G] :=
  mapDomainRingHom k (C P).subtype (TauCeti.brauerProjection P a)

def mark (P H : Subgroup G) (a : k[G]) := cut H (project P a)

theorem project_coeff (P : Subgroup G) (a : k[G]) (x : G) :
    (project P a).coeff x = if x ∈ C P then a.coeff x else 0 :=
  TauCeti.coeff_mapDomainRingHom_brauerProjection P a x

theorem mark_coeff (P H : Subgroup G) (a : k[G]) (x : H) :
    (mark P H a).coeff x = if x.val ∈ C P then a.coeff x.val else 0 := by
  rw [mark,cut_coeff,project_coeff]

theorem mark_sub (P H : Subgroup G) (a b : k[G]) :
    mark P H (a - b) = mark P H a - mark P H b := by
  simp only [mark, project, map_sub]

theorem conj_coeff (ha : Central a) (g x : G) : a.coeff (g*x*g⁻¹) = a.coeff x :=
  ha.coeff (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g,rfl⟩)).symm

theorem mark_central (hn : H ≤ N P) (ha : Central a) : Central (mark P H a) := by
  apply central_of_coeff
  intro x y h
  obtain ⟨g,rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hc : g.val ∈ N (C P) := normalizes_centralizer (hn g.property)
  rw [mark_coeff,mark_coeff]
  change _ = if g.val*x.val*g.val⁻¹ ∈ C P then a.coeff (g.val*x.val*g.val⁻¹) else 0
  rw [← mem_normalizer_iff.mp hc _,conj_coeff ha]

/-- In the normalizer interval this is the standard Brauer correspondent. -/
theorem mark_eq_correspondent (hc : C P ≤ H) (a : k[G]) :
    mark P H a = TauCeti.brauerCorrespondent hc a := by
  ext x
  rw [mark_coeff]
  split
  · exact (TauCeti.coeff_brauerCorrespondent_of_mem a x ‹_›).symm
  · exact (TauCeti.coeff_brauerCorrespondent_of_notMem a x ‹_›).symm

variable [Fact p.Prime] [CharP k p] [Finite G]

theorem mark_mul (hP : IsPGroup p P) (hc : C P ≤ H) (ha : Central a) (hb : Central b) :
    mark P H (a*b) = mark P H a * mark P H b := by
  simp only [mark_eq_correspondent hc]
  exact TauCeti.brauerCorrespondent_mul hc hP
    (TauCeti.mem_conjInvariants_iff_coeff.mpr fun g _ => conj_coeff ha g)
    (TauCeti.mem_conjInvariants_iff_coeff.mpr fun g _ => conj_coeff hb g)

theorem mark_idem (hP : IsPGroup p P) (hc : C P ≤ H) (ha : Central a)
    (hi : IsIdempotentElem a) : IsIdempotentElem (mark P H a) := by
  unfold IsIdempotentElem
  rw [← mark_mul hP hc ha ha,hi.eq]

end

/-! ## Projection under maps invariant on conjugation by a p-group -/

variable {p : ℕ} {k G L : Type u} [Field k] [Group G] [Group L] [Finite G]
    {P H : Subgroup G} {a b : k[G]}

variable [Fact p.Prime] [CharP k p]

theorem invariant_project {V : Type*} [AddCommGroup V] [Module k V]
    (hP : IsPGroup p P) (ha : Central a) (F : k[G] →ₗ[k] V)
    (hF : ∀ g ∈ P, ∀ x, F (of k G (g*x*g⁻¹)) = F (of k G x)) :
    F a = F (project P a) := by
  let _ := Fintype.ofFinite G
  have hf (g : G) (hg : g ∈ P) (x : G) :
      a.coeff (g*x*g⁻¹) • F (of k G (g*x*g⁻¹)) = a.coeff x • F (of k G x) := by
    rw [hF g hg,conj_coeff ha]
  conv => lhs; rw [← expansion a,map_sum]; simp only [map_smul]
  rw [hP.sum_eq_sum_centralizer_of_nsmul_eq_zero
    (fun v : V => by rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero, zero_smul])
    _ hf, Finset.sum_filter]
  conv => rhs; rw [← expansion (project P a),map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_smul,project_coeff]
  split <;> simp

theorem push_mark (hP : IsPGroup p P) (hl : P ≤ H) (ha : Central a)
    (f : H →* L) (hk : P.subgroupOf H ≤ f.ker) :
    push f (cut H a) = push f (mark P H a) := by
  let F := (push (k := k) f).toLinearMap.comp (cut H)
  apply invariant_project hP ha F
  intro g hg x
  have hg' := hl hg
  have hq : f ⟨g,hg'⟩ = 1 := hk (show (⟨g,hg'⟩ : H) ∈ P.subgroupOf H from hg)
  have hm := mem_normalizer_iff.mp (le_normalizer hg') x
  change push f (cut H (of k G _)) = push f (cut H (of k G _))
  by_cases hx : x ∈ H
  · rw [cut_of_mem _ (hm.mp hx),cut_of_mem _ hx,push_of,push_of]
    change of k L (f (⟨g,hg'⟩ * ⟨x,hx⟩ * (⟨g,hg'⟩ : H)⁻¹)) = _
    rw [map_mul f,map_mul f,map_inv f,hq,one_mul,inv_one,mul_one]
  · rw [cut_of_out _ (mt hm.mpr hx),cut_of_out _ hx]

theorem atSubgroup_eq (hP : IsPGroup p P) (ha : Central a) :
    atSubgroup P a = push (π P) (mark P (N P) a) := by
  exact push_mark hP le_normalizer ha (π P) (by unfold π; rw [QuotientGroup.ker_mk'])

theorem atSubgroup_idem (hP : IsPGroup p P) (ha : Central a) (hi : IsIdempotentElem a) :
    IsIdempotentElem (atSubgroup P a) := by
  rw [atSubgroup_eq hP ha]
  exact (mark_idem hP (centralizer_le_normalizer _) ha hi).map _

theorem atSubgroup_central (hP : IsPGroup p P) (ha : Central a) :
    Central (atSubgroup P a) := by
  rw [atSubgroup_eq hP ha]
  exact push_central _ (QuotientGroup.mk'_surjective _) (mark_central le_rfl ha)

theorem act_eq_of_push_eq (f : G →* L) (hf : Surjective f) (hk : IsPGroup p f.ker)
    (h : push f a = push f b) (X : SimpleClass k G) : act X a = act X b := by
  obtain ⟨Y,rfl⟩ := inflate_surjective_of_pKernel f hf hk X
  induction Y using Quotient.inductionOn with
  | _ S =>
    let T := S.inflate f hf
    have he (c : k[G]) : T.ρ.asAlgebraHom c = S.ρ.asAlgebraHom (push f c) :=
      DFunLike.congr_fun (inflate_action f hf S) c
    obtain ⟨e⟩ := Irrep.moduleEquiv (S := T.cls.out) (T := T) (Quotient.out_eq T.cls)
    change act T.cls a = act T.cls b
    apply LinearMap.ext
    intro v
    apply e.injective
    apply T.ρ.asModuleEquiv.injective
    rw [act_apply,act_apply,map_smul e,map_smul e,Representation.asModuleEquiv_map_smul,
      Representation.asModuleEquiv_map_smul,he,he,h]

theorem act_cut_eq (hP : IsPGroup p P) (hl : P ≤ H) (hn : H ≤ N P) (ha : Central a)
    (X : SimpleClass k H) : act X (cut H a) = act X (mark P H a) := by
  let _ := normal_subgroupOf_of_le_normalizer hn
  let f := QuotientGroup.mk' (P.subgroupOf H)
  have hk : f.ker = P.subgroupOf H := QuotientGroup.ker_mk' _
  exact act_eq_of_push_eq f (QuotientGroup.mk'_surjective _)
    (by rw [hk]; exact hP.of_equiv (subgroupOfEquivOfLe hl).symm)
    (push_mark hP hl ha f hk.ge) X

end AWC.Block
